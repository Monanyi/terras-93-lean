import Terras93.BlocksCore

namespace Terras93

/-- A nonempty contiguous portion of a block decomposition. -/
structure Segment where
  start : Nat
  finish : Nat
  steps : Nat
  odds : Nat
  starts : List Nat
  blocks : BlocksCore start finish steps odds starts
  nonempty : starts ≠ []

def Segment.runLen (s : Segment) := s.starts.length

theorem Segment.runLen_pos (s : Segment) : 0 < s.runLen := by
  exact List.length_pos_iff.mpr s.nonempty

/-- The list of segments is ordered, its endpoints fit exactly, and
    the specified initial and final states are preserved. -/
inductive Joins : Nat → Nat → List Segment → Prop
  | nil (x : Nat) : Joins x x []
  | cons {s : Segment} {rest : List Segment} {final : Nat}
      (tail : Joins s.finish final rest) : Joins s.start final (s::rest)

namespace BlocksCore

theorem starts_head {x y k d u : Nat} {us : List Nat}
    (h : BlocksCore x y k d (u::us)) : x = u := by
  cases h; rfl

/-- Split at a position, not at a value. In particular, repeated values
    in the trajectory do not collapse into a single cut. -/
theorem splitList {x final k d : Nat} {pre post : List Nat}
    (h : BlocksCore x final k d (pre ++ post)) :
    ∃ mid k₁ d₁ k₂ d₂,
      BlocksCore x mid k₁ d₁ pre ∧ BlocksCore mid final k₂ d₂ post ∧
      k = k₁+k₂ ∧ d = d₁+d₂ := by
  induction pre generalizing x k d with
  | nil => exact ⟨x, 0, 0, k, d, .nil _, h, by omega, by omega⟩
  | cons u us ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hx hy ha hb ho he tail =>
      obtain ⟨mid,k₁,d₁,k₂,d₂,left,right,hk,hd⟩ := ih tail
      exact ⟨mid,_,_,k₂,d₂,.cons hx hy ha hb ho he left,right,by omega,by omega⟩

private theorem cutSelected {p : Nat → Bool} {xs : List Nat} {r : Nat}
    (many : r+1 ≤ (xs.filter p).length) :
    ∃ pre u rest, xs = pre ++ (u::rest) ∧ p u = true ∧
      r+1 ≤ ((u::rest).filter p).length := by
  induction xs with
  | nil => simp at many
  | cons x xs ih =>
    cases hp : p x with
    | true => exact ⟨[],x,xs,rfl,hp,many⟩
    | false =>
      simp [hp] at many
      obtain ⟨pre,u,rest,he,hu,hr⟩ := ih many
      exact ⟨x::pre,u,rest,by rw [he,List.cons_append],hu,hr⟩

/-- Choose exactly r proper cuts, taking the first r qualifying positions
    after the initial position. -/
private theorem partition {x final k d : Nat} {starts : List Nat} {r : Nat}
    (blocks : BlocksCore x final k d starts) (p : Nat → Bool)
    (first : p x = true) (many : r+1 ≤ (starts.filter p).length) :
    ∃ ss : List Segment,
      ss.length = r+1 ∧ (ss.map Segment.odds).sum = d ∧
      (ss.map Segment.steps).sum = k ∧ (∀ s ∈ ss, p s.start = true) ∧
      Joins x final ss ∧ ss.flatMap Segment.starts = starts := by
  induction r generalizing x k d starts with
  | zero =>
    have ne : starts ≠ [] := by intro he; simp [he] at many
    let seg : Segment := ⟨x,final,k,d,starts,blocks,ne⟩
    refine ⟨[seg], rfl, ?_, ?_, ?_, Joins.cons (s := seg) (.nil final), ?_⟩ <;> simp [seg, first]
  | succ r ih =>
    cases starts with
    | nil => simp at many
    | cons u us =>
      have hx := starts_head blocks
      subst u
      rw [List.filter_cons_of_pos first, List.length_cons] at many
      obtain ⟨pre,v,rest,he,hv,hlen⟩ :=
        cutSelected (p := p) (xs := us) (r := r) (by omega)
      subst us
      rw [← List.cons_append] at blocks
      obtain ⟨mid,k₁,d₁,k₂,d₂,left,right,hk,hd⟩ := splitList blocks
      have hm := starts_head right
      subst mid
      obtain ⟨tail,hl,ho,hs,hp,hj,hcat⟩ := ih right hv hlen
      let seg : Segment := ⟨x,v,k₁,d₁,x::pre,left,by simp⟩
      refine ⟨seg::tail, by simp [hl], ?_, ?_, ?_, Joins.cons (s := seg) hj, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ho]
        exact hd.symm
      · simp only [List.map_cons, List.sum_cons, hs]
        exact hk.symm
      · intro s h
        rcases List.mem_cons.mp h with h | h
        · subst s; exact first
        · exact hp s h
      · rw [List.flatMap_cons,hcat]; rfl

end BlocksCore

theorem Segment.first_mem (s : Segment) : s.start ∈ s.starts := by
  obtain ⟨x,y,k,d,starts,bl,ne⟩ := s
  cases starts with
  | nil => exact (ne rfl).elim
  | cons u us =>
    have := BlocksCore.starts_head bl
    exact List.mem_cons.mpr (.inl this)

theorem Joins.initial_mem {x final : Nat} {ss : List Segment} (h : Joins x final ss) :
    x = final ∨ x ∈ ss.flatMap Segment.starts := by
  cases h with
  | nil => exact .inl rfl
  | @cons s rest final _ =>
    exact .inr (List.mem_append_left _ s.first_mem)

theorem Joins.finish_mem {x final : Nat} {ss : List Segment} (h : Joins x final ss) :
    ∀ s ∈ ss, s.finish = final ∨ s.finish ∈ ss.flatMap Segment.starts := by
  induction h with
  | nil => simp
  | @cons s rest final htail ih =>
    intro t ht
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ht with he | hin
    · subst t
      rcases htail.initial_mem with h | h
      · exact .inl h
      · exact .inr (List.mem_append_right _ h)
    · rcases ih t hin with hf | hm
      · exact .inl hf
      · exact .inr (List.mem_append_right _ hm)

theorem Segment.runLen_sum (ss : List Segment) :
    (ss.map Segment.runLen).sum = (ss.flatMap Segment.starts).length := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
    rfl

/-- Exact restart decomposition. Filtering counts positions, including
    duplicate values. All local starts and internal endpoints belong to the
    original list, allowing lower bounds to be reused in each segment. -/
theorem BlocksCore.restart {x final k d : Nat} {starts : List Nat} {r : Nat}
    (blocks : BlocksCore x final k d starts) (p : Nat → Bool)
    (first : p x = true) (many : r+1 ≤ (starts.filter p).length) :
    ∃ ss : List Segment,
      ss.length = r+1 ∧
      (ss.map Segment.runLen).sum = starts.length ∧
      (ss.map Segment.odds).sum = d ∧
      (ss.map Segment.steps).sum = k ∧
      (∀ s ∈ ss, p s.start = true) ∧
      Joins x final ss ∧
      ss.flatMap Segment.starts = starts ∧
      (∀ s ∈ ss, ∀ u ∈ s.starts, u ∈ starts) ∧
      (∀ s ∈ ss, s.finish = final ∨ s.finish ∈ starts) := by
  obtain ⟨ss,hl,ho,hs,hp,hj,hcat⟩ := blocks.partition p first many
  refine ⟨ss,hl,by rw [Segment.runLen_sum,hcat],ho,hs,hp,hj,hcat,?_,?_⟩
  · intro s hm u hu
    rw [← hcat]
    exact List.mem_flatMap.mpr ⟨s,hm,hu⟩
  · rw [← hcat]
    exact hj.finish_mem

theorem Segment.runLens_pos (ss : List Segment) :
    ∀ t ∈ ss.map Segment.runLen, 0 < t := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  exact s.runLen_pos

end Terras93
