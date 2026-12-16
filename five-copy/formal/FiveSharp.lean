import FiveSlope

/-! No smaller uniform factor than four works, already in dimension five. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset

def ground : State 1 := fun x => if x = 0 then 1 else 0

lemma ground_stab : stabilizer ground := by
  let L := univ.filter (fun u : Point 1 => u.1 = 0)
  have mem (u : Point 1) : u ∈ L ↔ u.1 = 0 := by simp [L]
  refine ⟨fun h => ?_,L,?_,?_⟩
  · have hh := congrFun h 0
    simp [ground] at hh
  · intro v
    rw [mem]
    constructor
    · intro hv u hu
      simp [bracket,hv,(mem _).mp hu]
    intro hv
    have hh := hv (0,single 1) ((mem _).mpr rfl)
    simp only [bracket, Pi.zero_apply,mul_zero,sub_zero,pair,Fin.sum_univ_one,single_val,one_mul] at hh
    exact zero_single hh
  intro v hv
  refine ⟨0,?_⟩
  funext x
  by_cases hx : x=0 <;> simp [weyl,ground,hx,(mem _).mp hv]

lemma ground_overlap (ψ : State 1) (hn : normalized ψ) : ‖ψ 0‖^2 ≤ fidelity ψ := by
  have h := fidelity_bound ψ hn ground ground_stab
  have he : energy ground = 1 := by
    rw [energy,Fintype.sum_eq_single (0 : V 1)]
    · simp [ground]
    intro x hx
    simp [ground,hx]
  have ho : ov ψ ground = conj (ψ 0) := by simp [ov,ground]
  rwa [he,mul_one,ho,Complex.norm_conj] at h

def twoTerm (d : ℝ) : State 1 := fun x =>
  if x 0 = 0 then ↑(Real.sqrt (1-d)) else if x 0 = 1 then ↑(Real.sqrt d) else 0

lemma two_bits (d : ℝ) : bits (twoTerm d) := by
  intro x hx
  by_contra! h
  exact hx (by simp [twoTerm,h.1,h.2])

lemma two_mass (d : ℝ) (hd : 0 ≤ d) (h1 : d ≤ 1) (j : K) :
    ‖twoTerm d (single j)‖^2 = if j = 0 then 1-d else if j=1 then d else 0 := by
  simp only [twoTerm,single_val]
  split_ifs <;> simp [Real.sq_sqrt hd, Real.sq_sqrt (sub_nonneg.mpr h1)]

lemma two_norm (d : ℝ) (hd : 0 ≤ d) (h1 : d ≤ 1) : normalized (twoTerm d) := by
  rw [normalized,← Equiv.sum_comp single,five_sum]
  simp +decide only [two_mass d hd h1,↓reduceIte]
  ring

lemma two_success (d : ℝ) (hd : 0 ≤ d) (h1 : d ≤ 1) :
    success (twoTerm d) = 4*d - 8*d^2 + 8*d^3 - 4*d^4 := by
  rw [success_bits (two_bits d) (two_norm d hd h1),← Equiv.sum_comp single,five_sum]
  simp +decide only [show (10 : ℕ) = 2*5 from rfl,pow_mul,two_mass d hd h1,↓reduceIte]
  ring

theorem sharp_slope (c : ℝ) (hc : c < 4) :
    ∃ ψ : State 1, normalized ψ ∧ ¬stabilizer ψ ∧ c*(1 - fidelity ψ) < success ψ := by
  let d := (4 - max c 0)/16
  have hd : 0 < d := div_pos (sub_pos.mpr (max_lt hc (by norm_num))) (by norm_num)
  have h1 : d ≤ 1 := by unfold d; linarith [le_max_right c 0]
  have hn := two_norm d hd.le h1
  have hm := ground_overlap _ hn
  change ‖twoTerm d (single 0)‖^2 ≤ _ at hm
  rw [two_mass d hd.le h1,if_pos rfl] at hm
  have hu : 0 ≤ 1 - fidelity (twoTerm d) := sub_nonneg.mpr (fidelity_le _ hn)
  have hlt : max c 0 * d < success (twoTerm d) := by
    rw [two_success d hd.le h1,show max c 0 = 4-16*d by unfold d; ring]
    linarith only [sq_pos_of_pos hd,show 0 < d^3 * (2-d) from
      mul_pos (by positivity) (by linarith)]
  refine ⟨twoTerm d,hn,?_,?_⟩
  · intro hs
    rw [stab_reject hs] at hlt
    exact (not_lt.mpr (mul_nonneg (le_max_right c 0) hd.le)) hlt
  exact lt_of_le_of_lt (mul_le_mul (le_max_left c 0) (by linarith) hu (le_max_right c 0)) hlt

#print axioms sharp_slope
end Five
