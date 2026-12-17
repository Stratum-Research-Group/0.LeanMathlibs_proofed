import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace SameResidueFieldExtension
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def congruentSubalgebra (R R' : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (hR : R ≤ R') :
    Subalgebra k Ω where
  carrier := {g | g ∈ R' ∧ ∃ g₀ ∈ R, MemIdealSpan R' z (g - g₀)}
  mul_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨mul_mem ha hb, a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    have : a * b - a₀ * b₀ = a * (b - b₀) + b₀ * (a - a₀) := by ring
    rw [this]; exact (hB.mul_left ha).add (hA.mul_left (hR hb₀))
  add_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨add_mem ha hb, a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    have : a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
    rw [this]; exact hA.add hB
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k Ω c, R.algebraMap_mem c, by
    rw [sub_self]; exact MemIdealSpan.zero⟩

end SameResidueFieldExtension

theorem chartExtendsSameResidueField_of_isAlgClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ChartExtendsSameResidueField k Ω w := by
  intro l K' C s r' c' x' y' R' hK hR' hs hx hy hz hxy hvi hr hsd hdim
  subst hK
  set z : Fin r' ⊕ Fin c' → Ω := Sum.elim x' y' with hzdef
  have hle1 : ∀ f ∈ R', w f ≤ 1 := by
    rw [hR']; exact valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin hw (fun f hf => C.valuation_le_one hf) hs)
  have hCR : C.R ≤ R' := by rw [hR']; exact le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hBR : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ R' := by rw [hR']; exact le_localizationAtCenterSubalgebra _
  have hz1 : ∀ i, w (z i) < 1 := by rintro (i|j); exacts [(hx i).2, (hy j).2]
  have hI : ∀ f, MemIdealSpan R' z f → w f < 1 := fun f hf => MemIdealSpan.valuation_lt_one hle1 hz1 hf
  have hcong : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), ∃ g₀ ∈ C.R, MemIdealSpan R' z (g - g₀) := by
    intro g hg
    have : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ SameResidueFieldExtension.congruentSubalgebra C.R R' z hCR := by
      refine sup_le (fun g hg => ⟨hCR hg, g, hg, by rw [sub_self]; exact MemIdealSpan.zero⟩) ?_
      rw [Algebra.adjoin_le_iff]
      intro a ha
      obtain ⟨a₀, ha₀, h⟩ := hz a (Finset.mem_coe.mp ha)
      exact ⟨hBR ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin ha)),
        a₀, ha₀, h⟩
    exact (this hg).2
  have hsmall : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w g < 1 → MemIdealSpan R' z g := by
    intro g hg h1
    obtain ⟨g₀, hg₀, hd⟩ := hcong g hg
    have h0 : w g₀ < 1 := by
      have : g₀ = g - (g - g₀) := by ring
      rw [this]; exact Valuation.map_sub_lt _ h1 (hI _ hd)
    have h2 : MemIdealSpan R' z g₀ := MemIdealSpan.trans hCR hxy (C.memIdealSpan_params hg₀ h0)
    have : g = (g - g₀) + g₀ := by ring
    rw [this]; exact hd.add h2
  have hmemR' : ∀ f ∈ R', ∃ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω),
      ∃ h ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w h = 1 ∧ f = g / h := by
    intro f hf; rw [hR'] at hf; exact hf
  have hden : ∀ f ∈ R', ∃ f₀ ∈ C.R, w (f - f₀) < 1 := by
    intro f hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hmemR' f hf
    obtain ⟨g₀, hg₀, hdg⟩ := hcong g hg
    obtain ⟨h₀, hh₀, hdh⟩ := hcong h hh
    have hh₀1 : w h₀ = 1 := by
      have : h₀ = h - (h - h₀) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hI _ hdh), h1]
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hh₀0 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
    refine ⟨g₀ / h₀, by rw [div_eq_mul_inv]; exact mul_mem hg₀ (C.inv_mem hh₀ hh₀1), ?_⟩
    have hnum : MemIdealSpan R' z (h₀ * (g - g₀) - g₀ * (h - h₀)) :=
      (hdg.mul_left (hCR hh₀)).sub (hdh.mul_left (hCR hg₀))
    have e : g / h - g₀ / h₀ = (h₀ * (g - g₀) - g₀ * (h - h₀)) * (h * h₀)⁻¹ := by
      field_simp; ring
    rw [e, map_mul, map_inv₀, map_mul, h1, hh₀1]; simpa using hI _ hnum
  have hWR : ∀ p : MvPolynomial (Fin C.s) k, MvPolynomial.aeval C.W p ∈ C.R := by
    intro p
    have : MvPolynomial.aeval C.W p ∈ Algebra.adjoin k (Set.range C.W) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    exact Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact C.W_mem l) this
  obtain ⟨B, hB, hRB⟩ := C.exists_isAffineModel_localRing_eq
  let C' : MonomialChart w (l ⊔ IntermediateField.adjoin k (s : Set Ω)) :=
    { r := r', c := c', s := C.s, x := x', y := y', W := C.W, R := R'
      aff := ⟨B ⊔ Algebra.adjoin k (s : Set Ω), hB.sup_adjoin hw s hs, by
        rw [hR', hRB, localizationAtCenterSubalgebra_sup_left]; exact coe_localizationAtCenterSubalgebra _⟩
      x_mem := hx
      y_mem := hy
      W_mem := fun l => hCR (C.W_mem l)
      max_eq := by
        intro f hf h1
        obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmemR' f hf
        have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
        have hinv : h⁻¹ ∈ R' := by rw [hR']; exact inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra _ hh) hh1
        have : MemIdealSpan R' z (h⁻¹ * g) := (hsmall g hg hg1).mul_left hinv
        rw [div_eq_mul_inv, mul_comm]; exact memIdealSpan_sum_elim_iff.mp this
      valIndep := hvi
      resIndep := C.resIndep
      res_sep := by
        intro f hf
        obtain ⟨f₀, hf₀, hd⟩ := hden f hf
        obtain ⟨G, hG1, hG2⟩ := C.res_sep f₀ hf₀
        have key : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ C.R) → w (P.eval f - P.eval f₀) < 1 :=
          fun P hP => lt_of_le_of_lt (valuation_eval_sub_le (fun i => C.valuation_le_one (hP i)) (hle1 f hf)
            (C.valuation_le_one hf₀)) hd
        have hPc : ∀ i, (G.map (MvPolynomial.aeval C.W).toRingHom).coeff i ∈ C.R := by
          intro i; rw [coeff_map]; exact hWR _
        have hDc : ∀ i,
            (derivative (G.map (MvPolynomial.aeval C.W).toRingHom)).coeff i ∈ C.R := by
          intro i; rw [coeff_derivative]
          exact mul_mem (hPc _) (add_mem (natCast_mem _ _) (one_mem _))
        refine ⟨G, ?_, ?_⟩
        · have e : ∀ a b : Ω, a = (a - b) + b := fun a b => by ring
          rw [e ((G.map (MvPolynomial.aeval C.W).toRingHom).eval f)
            ((G.map (MvPolynomial.aeval C.W).toRingHom).eval f₀)]
          exact Valuation.map_add_lt _ (key _ hPc) hG1
        · have e : ∀ a b : Ω, a = b + (a - b) := fun a b => by ring
          rw [e ((derivative (G.map (MvPolynomial.aeval C.W).toRingHom)).eval f)
            ((derivative (G.map (MvPolynomial.aeval C.W).toRingHom)).eval f₀),
            Valuation.map_add_eq_of_lt_left _ (by rw [hG2]; exact key _ hDc), hG2]
      r_eq := hr
      s_eq := hsd
      dim_eq := hdim }
  exact ⟨C', rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, ⟨rfl, fun l => rfl⟩⟩

end Desingularization.SemistableReduction.Charts
