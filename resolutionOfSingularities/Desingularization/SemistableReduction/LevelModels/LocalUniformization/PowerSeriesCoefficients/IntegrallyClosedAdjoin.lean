import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralSeminormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem map_mem_map_iff (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) (f : K) : i f ∈ R.map (i.restrictScalars vk.integer) ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) (f : K) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [map_mem_map_iff, ← map_inv₀, map_mem_map_iff, map_ne_zero]

theorem le_normalization (A : Subalgebra vk.integer L) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

def ringEquivOfMemIff {S T : Type*} [SetLike S L] [SubringClass S L] [SetLike T L] [SubringClass T L] (P : S) (Q : T)
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P ≃+* Q where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
  induction e with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ e ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  haveI := isIntegrallyClosed_mvPolynomial_fin A (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv A (Fintype.equivFin ι)).symm.toRingEquiv

theorem mem_adjoin_iff_mem_sup (R : Subalgebra vk.integer L) {ι : Type} (a : ι → L) (x : L) :
    x ∈ Algebra.adjoin R (Set.range a) ↔ x ∈ R ⊔ Algebra.adjoin vk.integer (Set.range a) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin hx)
    | algebraMap r => exact (le_sup_left : R ≤ _) r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    refine (sup_le (fun y hy => ?_) ?_ : R ⊔ Algebra.adjoin vk.integer (Set.range a) ≤
      (Algebra.adjoin R (Set.range a)).restrictScalars vk.integer) hx
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : R)
    · refine Algebra.adjoin_le fun y hy => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (R := R) hy

theorem isIntegrallyClosed_sup_adjoin (S : Subalgebra vk.integer L) [IsIntegrallyClosed S] {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent S v) : IsIntegrallyClosed (S ⊔ Algebra.adjoin vk.integer (Set.range v) : Subalgebra vk.integer L) := by
  haveI := isIntegrallyClosed_mvPolynomial S ι
  haveI : IsIntegrallyClosed (Algebra.adjoin S (Set.range v)) :=
    IsIntegrallyClosed.of_equiv hv.aevalEquiv.toRingEquiv
  exact IsIntegrallyClosed.of_equiv (ringEquivOfMemIff _ _ (mem_adjoin_iff_mem_sup S v))

theorem isIntegrallyClosed_away (hB : SpecLocalizationProperties vk) (D : Subalgebra vk.integer L) [IsIntegrallyClosed D] {m : L} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (away D m) := by
  have hle : D ≤ away D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (away D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ away D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (away D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : L)) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : L) * (((⟨m, hm⟩ : D) ^ n : D) : L) = m ^ n * z
      simp [mul_comm]
    · have : (x : L) = y := congrArg (fun t : away D m => (t : L)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (away D m) M hM

theorem mem_of_isIntegral_of_isIntegrallyClosed (A : Subalgebra vk.integer L) [IsIntegrallyClosed A]
    (hfrac : ∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : ∀ x : L, IsIntegral A x → x ∈ A := by
  haveI : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hx
  exact y.2

theorem normalization_eq_self (A : Subalgebra vk.integer L) (h : ∀ x : L, IsIntegral A x → x ∈ A) : GlobalPrincipalization.normalization A = A :=
  le_antisymm (Algebra.adjoin_le fun x hx => h x hx) (le_normalization A)

theorem mem_sup_adjoin_range (S : Subalgebra vk.integer L) {ι : Type} (v : ι → L) (a : ι) :
    v a ∈ S ⊔ Algebra.adjoin vk.integer (Set.range v) :=
  (le_sup_right : Algebra.adjoin vk.integer (Set.range v) ≤ S ⊔ Algebra.adjoin vk.integer (Set.range v)) (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem exists_eq_div_of_adjoin_eq_top (i : K →ₐ[k] L) (R : Subalgebra vk.integer K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → L)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (z : L) :
    ∃ a ∈ (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)), ∃ b ∈ (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)),
      b ≠ 0 ∧ z = a / b := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) := ⟨_, rfl⟩
  rw [← hD]
  let F : Subfield L := Subfield.closure (D : Set L)
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map (i.restrictScalars vk.integer), y ∈ D := fun y hy => by
    rw [hD]
    exact (le_sup_left : R.map (i.restrictScalars vk.integer) ≤ _) hy
  have hk : ∀ c : k, algebraMap k L c ∈ F := fun c => by
    obtain ⟨n, hn, d, hd, hd0, h⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.exists_mul_algebraMap_eq D c
    rw [show algebraMap k L c = n / d from by rw [← h]; field_simp]
    exact div_mem (hDF _ hn) (hDF _ hd)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ((map_mem_map_iff i R a).2 ha))) (hDF _ (hSD _ ((map_mem_map_iff i R b).2 hb)))
    · exact hDF _ (by rw [hD]; exact mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a)
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set L) ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem mul_coeff_eq_coeff_of_mul_aeval_eq (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) (x : L) (hx : x ∈ i.fieldRange) (P Q : MvPolynomial ι S)
    (h : x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q) (d : ι →₀ ℕ) :
    x * ((MvPolynomial.coeff d P : S) : L) = ((MvPolynomial.coeff d Q : S) : L) := by
  have h2 := (algebraicIndependent_iff_injective_aeval.1 hv)
    (a₁ := MvPolynomial.C ⟨x, hx⟩ * P.map (toFieldRange i S hS)) (a₂ := Q.map (toFieldRange i S hS))
    (by rw [map_mul, MvPolynomial.aeval_C, aeval_map_toFieldRange, aeval_map_toFieldRange]; exact h)
  have := congrArg (fun q => ((MvPolynomial.coeff d q : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, toFieldRange] using this

theorem aeval_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R' : Subalgebra vk.integer L} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (S : Subalgebra vk.integer L) {ι : Type}
    (v : ι → L) (hv : ∀ a, v a ∈ R') (P : MvPolynomial ι S) (hP : ∀ d, ((MvPolynomial.coeff d P : S) : L) ∈ nonunitsIn R') :
    MvPolynomial.aeval v P ∈ nonunitsIn R' := by
  rw [← hB.nonU_add hl, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  unfold span
  rw [SetLike.mem_coe]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hp : (∏ j ∈ d.support, v j ^ d j) ∈ R' := prod_mem fun j _ => pow_mem (hv j) _
  have := Submodule.smul_mem (Submodule.span R' (nonunitsIn R')) (⟨_, hp⟩ : R') (Submodule.subset_span (hP d))
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  exact this

theorem ideal_subset_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hX : IsSeparatedVariety X) (hπ : IsCoherentIdealSheaf X π)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
