import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
open Desingularization.LogResolution.ThickLocalUniformization

open Desingularization.LogResolution.LocalMonomialization

section
variable {R : Type*} [CommRing R]

theorem det_submatrix_eq_mul_of_entry_eq_sum {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (T : Matrix ι μ R) (A : Matrix ι κ R) (B : Matrix κ μ R)
    (h : ∀ i m, T i m = ∑ j, A i j * B j m) (e₁ : ι ≃ κ) (e₂ : ι ≃ μ) :
    (T.submatrix id e₂).det = (A.submatrix id e₁).det * (B.submatrix e₁ e₂).det := by
  rw [← det_mul]
  congr 1
  ext i l
  simp only [submatrix_apply, id, mul_apply, h]
  exact (Fintype.sum_equiv e₁ _ _ (fun _ => rfl)).symm

theorem det_submatrix_eq_or_eq_neg {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (M : Matrix κ κ' R) (e₁ : ι ≃ κ) (e₂ : ι ≃ κ') (f₁ : ι' ≃ κ) (f₂ : ι' ≃ κ') :
    (M.submatrix e₁ e₂).det = (M.submatrix f₁ f₂).det ∨
      (M.submatrix e₁ e₂).det = -(M.submatrix f₁ f₂).det := by
  have h1 : (M.submatrix e₁ e₂).det =
      ((M.submatrix f₁ f₂).submatrix id ((f₁.trans e₁.symm).trans (e₂.trans f₂.symm))).det := by
    rw [← det_submatrix_equiv_self (f₁.trans e₁.symm) (M.submatrix e₁ e₂)]
    congr 1
    ext i j
    simp
  rw [h1, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((f₁.trans e₁.symm).trans (e₂.trans f₂.symm))) with h | h <;>
    simp [h]

end

theorem det_mem_subalgebra {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra k Ω) (M : Matrix ι ι Ω) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (S.prod_mem fun i _ => h _ _) _

theorem valuation_eq_of_eq_or_eq_neg {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) {a b : Ω} (h : a = b ∨ a = -b) :
    w a = w b := by
  rcases h with rfl | rfl
  · rfl
  · exact Valuation.map_neg w b

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {K : IntermediateField k Ω}

theorem logNormalizer_ne_zero (C : ValuationChart w K) (i : C.CoordinateIndex) : C.logNormalizer i ≠ 0 := by
  rcases i with i | i
  · exact C.monomialCoords_ne_zero i
  · exact one_ne_zero

theorem isMonomial_logNormalizer (C : ValuationChart w K) (i : C.CoordinateIndex) : C.IsMonomial (C.logNormalizer i) := by
  rcases i with i | i
  · exact C.isMonomial_monomialCoords i
  · exact C.isMonomial_one

def coordInField (C : ValuationChart w K) (i : C.CoordinateIndex) : K := ⟨C.coords i, C.mem_of_mem_centerRing (C.coords_mem i)⟩

theorem eq_ringExpChar_of_charP (p : ℕ) [Fact p.Prime] [CharP Ω p] : p = ringExpChar Ω :=
  haveI : ExpChar Ω p := ExpChar.prime Fact.out
  (ringExpChar.eq Ω p).symm

theorem isPBasis_coordInField (C : ValuationChart w K) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) (coordInField C) := by
  intro f
  obtain ⟨a, ⟨ha, hf⟩, hu⟩ := C.pb f f.2
  refine ⟨fun I => ⟨a I, ha I⟩, ?_, fun b hb => ?_⟩
  · apply Subtype.ext
    simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
    push_cast
    exact hf
  · have := hu (fun I => (b I : Ω)) ⟨fun I => (b I).2, by
      have h := congrArg Subtype.val hb
      simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial] at h
      push_cast at h
      exact h⟩
    funext I
    exact Subtype.ext (congrFun this I)

theorem card_coordinateIndex_eq [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (C C' : ValuationChart w K) :
    Fintype.card C.CoordinateIndex = Fintype.card C'.CoordinateIndex := by
  haveI : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap K Ω) _).2 inferInstance
  obtain ⟨b, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) K (coordInField C) (isPBasis_coordInField C)
  obtain ⟨b', -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) K (coordInField C') (isPBasis_coordInField C')
  rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b']

noncomputable def chartIdxEquiv [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (C C' : ValuationChart w K) : C.CoordinateIndex ≃ C'.CoordinateIndex :=
  Fintype.equivOfCardEq (card_coordinateIndex_eq C C')

def derivMatrix (C : ValuationChart w K) {ι : Type} (d : ι → Derivation k K Ω) (τ : C.CoordinateIndex → K) :
    Matrix C.CoordinateIndex ι Ω := of fun i j => d j (τ i) / C.logNormalizer i

theorem of_div_logNormalizer_eq_submatrix_derivMatrix (C C' : ValuationChart w K) (e : C.CoordinateIndex ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k K Ω) (τ : C.CoordinateIndex → K) :
    Matrix.of (fun i j => d (e j) (τ i) / C.logNormalizer i) = (derivMatrix C d τ).submatrix id e := rfl

end

def derivationRestrict {K L : IntermediateField k Ω} (h : K ≤ L) (D : Derivation k L Ω) : Derivation k K Ω :=
  Derivation.mk' (D.toLinearMap.comp (IntermediateField.inclusion h).toLinearMap) fun a b => by
    simp [Algebra.smul_def]

theorem derivationRestrict_apply {K L : IntermediateField k Ω} (h : K ≤ L) (D : Derivation k L Ω) (f : K) :
    derivationRestrict h D f = D (IntermediateField.inclusion h f) := rfl

theorem derivation_div_eq_sum_dual_mul (hD : ExistsUniqueDualDerivations k Ω w) {L : IntermediateField k Ω} (C : ValuationChart w L)
    {d : C.CoordinateIndex → Derivation k L Ω} (hd : C.IsDualDerivations d) {τ : C.CoordinateIndex → L} (hτ : ∀ i, (τ i : Ω) = C.coords i)
    (D : Derivation k L Ω) (f : L) (ν : Ω) :
    D f / ν = ∑ j, d j f / ν * (D (τ j) / C.logNormalizer j) := by
  rw [((hD L C).2 d hd).2.2.2.2 D τ hτ f, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_isLogJacobian [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (hD : ExistsUniqueDualDerivations k Ω w) {K : IntermediateField k Ω} (C C' : ValuationChart w K) :
    ∃ J, C.IsLogJacobian C' J := by
  obtain ⟨d, hd⟩ := (hD K C').1
  exact ⟨_, chartIdxEquiv C C', d, coordInField C, hd, fun i => rfl, rfl⟩

theorem sq_mul_derivation_eq_sub {K : IntermediateField k Ω} (D : Derivation k K Ω) (f b : K) :
    (b : Ω) ^ 2 * D f = D (f * b) * b - ((f * b : K) : Ω) * D b := by
  rw [D.leibniz]
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
  ring

section
variable {K : IntermediateField k Ω} (D : Derivation k K Ω) (S : Subalgebra k Ω)

def HasLogDerivIn (f : K) : Prop := (f : Ω) ≠ 0 ∧ D f / f ∈ S

theorem HasLogDerivIn.one : HasLogDerivIn D S 1 := ⟨by simp, by simp⟩

theorem HasLogDerivIn.mul {f g : K} (hf : HasLogDerivIn D S f) (hg : HasLogDerivIn D S g) : HasLogDerivIn D S (f * g) := by
  obtain ⟨hf0, hf1⟩ := hf
  obtain ⟨hg0, hg1⟩ := hg
  refine ⟨by push_cast; exact mul_ne_zero hf0 hg0, ?_⟩
  have : D (f * g) / ((f * g : K) : Ω) = D g / g + D f / f := by
    rw [D.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    field_simp
  rw [this]
  exact add_mem hg1 hf1

theorem HasLogDerivIn.inv {f : K} (hf : HasLogDerivIn D S f) : HasLogDerivIn D S f⁻¹ := by
  obtain ⟨hf0, hf1⟩ := hf
  have hK : f ≠ 0 := fun h => hf0 (by simp [h])
  refine ⟨by simpa using hf0, ?_⟩
  have : D f⁻¹ / ((f⁻¹ : K) : Ω) = -(D f / f) := by
    rw [D.leibniz_inv]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_inv,
]
    push_cast
    field_simp
  rw [this]
  exact neg_mem hf1

theorem HasLogDerivIn.pow {f : K} (hf : HasLogDerivIn D S f) (n : ℕ) : HasLogDerivIn D S (f ^ n) := by
  induction n with
  | zero => simpa using HasLogDerivIn.one D S
  | succ n ih => rw [pow_succ]; exact ih.mul D S hf

theorem HasLogDerivIn.zpow {f : K} (hf : HasLogDerivIn D S f) (n : ℤ) : HasLogDerivIn D S (f ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hf.pow D S m
  · rw [_root_.zpow_neg, zpow_natCast]; exact (hf.pow D S m).inv D S

theorem HasLogDerivIn.prod {ι : Type*} (s : Finset ι) {F : ι → K} (h : ∀ i ∈ s, HasLogDerivIn D S (F i)) :
    HasLogDerivIn D S (∏ i ∈ s, F i) :=
  Finset.prod_induction F (HasLogDerivIn D S) (fun _ _ ha hb => ha.mul D S hb) (HasLogDerivIn.one D S) h

end

theorem logDeriv_mem_centerRing_of_isMonomial (hD : ExistsUniqueDualDerivations k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (j : C.CoordinateIndex) (f : K) (hf : C.IsMonomial (f : Ω)) :
    d j f / f ∈ C.R := by
  obtain ⟨ε, hε, hε1, a, hfa⟩ := hf
  have hD1 := ((hD K C).2 d hd).1
  set εK : K := ⟨ε, C.mem_of_mem_centerRing hε⟩
  set xK : Fin C.r → K := fun l => ⟨C.x l, C.mem_of_mem_centerRing (C.x_mem l).1⟩
  have hfe : f = εK * ∏ l, xK l ^ a l := by
    apply Subtype.ext
    rw [hfa]
    simp only [εK, xK, IntermediateField.coe_mul, IntermediateField.coe_prod]
    congr 1
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε1
  have h1 : HasLogDerivIn (d j) C.R εK := by
    refine ⟨hε0, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hD1 j εK hε) (C.inv_mem hε hε1)
  have h2 : ∀ l, HasLogDerivIn (d j) C.R (xK l) := fun l => by
    refine ⟨C.monomialCoords_ne_zero l, ?_⟩
    rw [hd j (Sum.inl l) (xK l) rfl]
    split_ifs
    · simp [ValuationChart.logNormalizer, xK, C.monomialCoords_ne_zero l]
    · simp
  have := (h1.mul _ _ (HasLogDerivIn.prod _ _ Finset.univ fun l _ => (h2 l).zpow _ _ (a l)))
  rw [← hfe] at this
  exact this.2

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
