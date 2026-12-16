import FiveClash

/-! Extending commuting labels and counting a maximal set by character sums. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

def isotropic (L : Finset (Point n)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, bracket u v = 0

def full (L : Finset (Point n)) : Prop :=
  ∀ v, v ∈ L ↔ ∀ u ∈ L, bracket u v = 0

theorem extend {S : Finset (Point n)} (h : isotropic S) :
    ∃ L : Finset (Point n), S ⊆ L ∧ full L := by
  classical
  let family := (univ : Finset (Point n)).powerset.filter (fun T => S ⊆ T ∧ isotropic T)
  have hs : S ∈ family := by simp [family, h]
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image family Finset.card ⟨_,hs⟩
  obtain ⟨hsub,hiso⟩ := (Finset.mem_filter.mp hL).2
  refine ⟨L,hsub,?_⟩
  intro v
  refine ⟨fun hv u hu => hiso u hu v hv,?_⟩
  intro hw
  by_contra hv
  have hi : isotropic (insert v L) := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx'
    · rcases mem_insert.mp hy with rfl|hy
      · exact bracket_same _
      · rw [bracket_anti,hw _ hy,neg_zero]
    · rcases mem_insert.mp hy with rfl|hy
      · exact hw _ hx'
      · exact hiso x hx' y hy
  have h' : insert v L ∈ family := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      Finset.Subset.trans hsub (subset_insert _ _),hi⟩
  have hc := hmax (insert v L) h'
  rw [card_insert_of_notMem hv] at hc
  exact Nat.not_succ_le_self _ hc

variable {L : Finset (Point n)}

theorem full.iso (h : full L) : isotropic L := fun u hu v hv => (h v).mp hv u hu
theorem full.zero (h : full L) : (0 : Point n) ∈ L := (h 0).mpr (by simp)
theorem full.add (h : full L) {u v : Point n} (hu : u ∈ L) (hv : v ∈ L) : u+v ∈ L := by
  apply (h _).mpr
  intro x hx
  rw [bracket_add, h.iso x hx u hu, h.iso x hx v hv, zero_add]
theorem full.neg (h : full L) {u : Point n} (hu : u ∈ L) : -u ∈ L := by
  apply (h _).mpr
  intro x hx
  rw [bracket_neg,h.iso x hx u hu,neg_zero]

theorem full.sum_shift (h : full L) {u : Point n} (hu : u ∈ L)
    (f : Point n → ℂ) : ∑ x ∈ L, f (u+x) = ∑ x ∈ L, f x := by
  refine sum_bij (fun x _ => u+x) (fun _ hx => h.add hu hx) ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ hxy
    exact add_left_cancel hxy
  · intro b hb
    exact ⟨-u+b, h.add (h.neg hu) hb, add_neg_cancel_left _ _⟩

theorem full.characters (h : full L) (s : Point n) :
    ∑ x ∈ L, phase (bracket x s) = if s ∈ L then (L.card:ℂ) else 0 := by
  by_cases hs : s ∈ L
  · rw [if_pos hs]
    calc
      _ = ∑ _x ∈ L, (1:ℂ) := by
        apply sum_congr rfl
        intro x hx
        rw [h.iso x hx s hs, phase.map_zero_eq_one]
      _ = _ := by simp
  rw [if_neg hs]
  have hbad := mt (h s).mpr hs
  push_neg at hbad
  obtain ⟨u,hu,hn⟩ := hbad
  by_contra hne
  have he : phase (bracket u s) = 1 := by
    apply mul_right_cancel₀ hne
    rw [one_mul, Finset.mul_sum]
    conv_rhs => rw [← h.sum_shift hu (fun x => phase (bracket x s))]
    apply sum_congr rfl
    intro x _
    rw [← AddChar.map_add_eq_mul, bracket_anti (u+x), bracket_add, bracket_anti s u,
      bracket_anti s x, neg_add, neg_neg, neg_neg]
  have hc := chord _ hn
  rw [he,sub_self,norm_zero] at hc
  norm_num at hc

theorem full.size (h : full L) : (L.card:ℝ) = 5^n := by
  have he : ((L.card:ℂ))^2 = ((5:ℂ)^n)^2 := by
    calc
      _ = ∑ s : Point n, if s ∈ L then (L.card:ℂ) else 0 := by
        rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
        simp [pow_two]
      _ = ∑ s : Point n, ∑ x ∈ L, phase (bracket x s) := by simp_rw [h.characters]
      _ = ∑ x ∈ L, if x=0 then ((5:ℂ)^n)^2 else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        simpa only [bracket_right_zero, sub_zero, bracket_neg, neg_eq_zero,
          ← bracket_anti x] using delta (-x) 0
      _ = _ := by simp [h.zero]
  have hr : (L.card:ℝ)^2 = ((5:ℝ)^n)^2 := by exact_mod_cast he
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hr.le
    |>.antisymm ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : 2 ≠ 0)).mp hr.ge)

#print axioms extend
#print axioms full.size
end Five
