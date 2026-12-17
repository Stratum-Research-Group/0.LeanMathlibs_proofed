import Mathlib
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitStandardEtale

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Polynomial IntermediateField

universe u

theorem mem_adjoin_of_isIntegral_of_bezout {R K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L) (hgen : IsIntegral R pb.gen) (p₁ p₂ : R[X])
    (hcond : derivative (minpoly R pb.gen) * p₁ + minpoly R pb.gen * p₂ = 1) {z : L}
    (hz : IsIntegral R z) : z ∈ Algebra.adjoin R ({pb.gen} : Set L) := by
  haveI : Module.Finite K L := pb.finite
  have hd := Algebra.discr_mul_isIntegral_mem_adjoin (R := R) (K := K) hgen hz
  have hmin : minpoly K pb.gen = (minpoly R pb.gen).map (algebraMap R K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hgen
  have hf0 : aeval pb.gen (minpoly R pb.gen) = 0 := minpoly.aeval R pb.gen
  have hab : aeval pb.gen (derivative (minpoly R pb.gen)) * aeval pb.gen p₁ = 1 := by
    have h := congrArg (aeval pb.gen) hcond
    simpa [hf0] using h
  have hA : Algebra.IsIntegral R (Algebra.adjoin R ({pb.gen} : Set L)) :=
    Algebra.IsIntegral.adjoin (fun x hx => (Set.mem_singleton_iff.mp hx) ▸ hgen)
  have hint : ∀ p : R[X], IsIntegral R (aeval pb.gen p) := fun p =>
    (Algebra.IsIntegral.isIntegral (R := R)
      (⟨aeval pb.gen p, aeval_mem_adjoin_singleton R pb.gen⟩ : Algebra.adjoin R ({pb.gen} : Set L))).map
      (Algebra.adjoin R ({pb.gen} : Set L)).val
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm K (hint (derivative (minpoly R pb.gen))))
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm K (hint p₁))
  have hab' : a * b = 1 := by
    apply IsFractionRing.injective R K
    rw [_root_.map_mul, ha, hb, ← _root_.map_mul, hab, _root_.map_one, _root_.map_one]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Algebra.discr K pb.basis =
      (-1) ^ m * Algebra.norm K (aeval pb.gen (minpoly K pb.gen).derivative) :=
    ⟨_, Algebra.discr_powerBasis_eq_norm K pb⟩
  have hdisc : Algebra.discr K pb.basis = algebraMap R K ((-1) ^ m * a) := by
    rw [hm, hmin, derivative_map, aeval_map_algebraMap, ← ha]
    simp
  have hw : IsUnit ((-1 : R) ^ m * a) := (isUnit_neg_one.pow _).mul (IsUnit.of_mul_eq_one b hab')
  obtain ⟨v, hv⟩ := hw
  rw [hdisc, algebraMap_smul, ← hv] at hd
  have hz2 : z = ((v⁻¹ : Rˣ) : R) • ((v : R) • z) := by rw [smul_smul, Units.inv_mul, one_smul]
  rw [hz2]
  exact Subalgebra.smul_mem _ hd _

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_adjoin_root_unit_of_isIntegral [CharZero k] (R : Subalgebra k E) (hR : IsNormalDomE R) (uu l : E) (n : ℕ)
    (hu : uu ∈ R) (hu' : uu⁻¹ ∈ R) (hl : l ^ (n + 1) = uu) (z a b : E)
    (ha : a ∈ Algebra.adjoin R ({l} : Set E)) (hb : b ∈ Algebra.adjoin R ({l} : Set E)) (hzab : z = a / b)
    (hzint : IsIntegral R z) : z ∈ Algebra.adjoin R ({l} : Set E) := by
  haveI hIC := isIntegrallyClosed_of_isNormalDomE R hR
  have hint := isIntegral_of_pow_succ_mem R uu l n hu hl
  obtain ⟨p₁, p₂, hcond⟩ := exists_bezout_minpoly_derivative_of_root_unit R uu l n hu hu' hl
  let K : IntermediateField k E := IntermediateField.adjoin k (R : Set E)
  have hle : R ≤ K.toSubalgebra := fun x hx => IntermediateField.subset_adjoin k _ hx
  letI : Algebra R K := (Subalgebra.inclusion hle).toAlgebra
  haveI : FaithfulSMul R K := Subalgebra.inclusion.faithfulSMul hle
  haveI : IsFractionRing R K := IsFractionRing.of_field R K fun x => by
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
    rw [Algebra.adjoin_eq] at hr hs
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [hrs]
    rfl
  haveI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hintK : IsIntegral K l := hint.tower_top
  letI : Algebra R K⟮l⟯ := ((algebraMap K K⟮l⟯).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R K K⟮l⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R K⟮l⟯ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional K K⟮l⟯ := IntermediateField.adjoin.finiteDimensional hintK
  let pb := IntermediateField.adjoin.powerBasis hintK
  let ι : K⟮l⟯ →ₐ[R] E := IsScalarTower.toAlgHom R K⟮l⟯ E
  have hι : Function.Injective ι := Subtype.val_injective
  have hgen : ι pb.gen = l := rfl
  have hgenI : IsIntegral R pb.gen := (isIntegral_algHom_iff ι hι).mp (by rw [hgen]; exact hint)
  have hmin : minpoly R pb.gen = minpoly R l := by rw [← minpoly.algHom_eq ι hι, hgen]
  have hTL : ∀ x ∈ Algebra.adjoin R ({l} : Set E), x ∈ K⟮l⟯ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact mem_adjoin_simple_self K l
    | algebraMap r => exact IntermediateField.algebraMap_mem K⟮l⟯ (⟨r.1, hle r.2⟩ : K)
    | add x y _ _ hx hy => exact AddMemClass.add_mem hx hy
    | mul x y _ _ hx hy => exact MulMemClass.mul_mem hx hy
  have hzL : z ∈ K⟮l⟯ := by rw [hzab]; exact _root_.div_mem (hTL a ha) (hTL b hb)
  let z' : K⟮l⟯ := ⟨z, hzL⟩
  have hz' : IsIntegral R z' := (isIntegral_algHom_iff ι hι).mp hzint
  have hmem := mem_adjoin_of_isIntegral_of_bezout (K := K) pb hgenI p₁ p₂ (hmin ▸ hcond) hz'
  have h2 : ι z' ∈ (Algebra.adjoin R ({pb.gen} : Set K⟮l⟯)).map ι := Subalgebra.mem_map.mpr ⟨z', hmem, rfl⟩
  rw [← Algebra.adjoin_image, Set.image_singleton, hgen] at h2
  exact h2

theorem etale_adjoin_root_unit [CharZero k] (R : Subalgebra k E) (hR : IsNormalDomE R) (uu l : E) (n : ℕ)
    (hu : uu ∈ R) (hu' : uu⁻¹ ∈ R) (hl : l ^ (n + 1) = uu) :
    Algebra.Etale R (Algebra.adjoin R ({l} : Set E)) := by
  haveI hIC := isIntegrallyClosed_of_isNormalDomE R hR
  have hint := isIntegral_of_pow_succ_mem R uu l n hu hl
  obtain ⟨p₁, p₂, hcond⟩ := exists_bezout_minpoly_derivative_of_root_unit R uu l n hu hu' hl
  let P : StandardEtalePair R :=
    { f := minpoly R l, monic_f := minpoly.monic hint, g := 1, cond := ⟨p₁, p₂, 0, by rw [pow_zero, hcond]⟩ }
  let M := Submonoid.powers (AdjoinRoot.mk P.f P.g)
  have hM : M ≤ IsUnit.submonoid (AdjoinRoot P.f) := by
    rintro _ ⟨j, rfl⟩
    show IsUnit _
    simp [P]
  let e1 : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g) := P.equivAwayAdjoinRoot
  let e2 : AdjoinRoot P.f ≃ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    (IsLocalization.atUnits (AdjoinRoot P.f) M hM).restrictScalars R
  let e3 : AdjoinRoot (minpoly R l) ≃ₐ[R] Algebra.adjoin R ({l} : Set E) := minpoly.equivAdjoin hint
  exact Algebra.Etale.of_equiv ((e1.trans e2.symm).trans e3)

end Foliation.AllRanks.Global.Stages
