import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisResidueFieldDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_localizationAt (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) :
    IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isLocalization_atPrime_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) :
    @IsLocalization.AtPrime A _ (localizationAt A P) _
      (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra P hp := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]
end

theorem zariskiChartRankAtCenterPoints_of_kunzRegularity (hK : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) (Λ : Type u) [CommRing Λ]
    [IsLocalRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEqOnCenter Λ := by
  intro p _ κ _ _ red e m s t φ hB K _ _ hpK π U c R hR h1
  obtain ⟨q, hq, rfl⟩ := hR
  haveI := hq
  haveI : IsNoetherianRing Λ := hB.noeth
  haveI : IsNoetherianRing c.A := by
    haveI : Algebra.FiniteType Λ c.A := (Subalgebra.fg_iff_finiteType c.A).1 c.chart.1
    exact Algebra.FiniteType.isNoetherianRing Λ c.A
  set x : c.A := ∏ i, c.xA i ^ c.C.α i with hx
  have hxι : c.fch.ι x = Ideal.Quotient.mk _ c.C.monomial := by
    simp only [hx, map_prod, map_pow, c.hx, StrictLogChart.monomial, StrictLogChart.coord]
  have hxq : x ∈ q := by
    by_contra hxq
    apply h1
    rw [c.pi _ ⟨q, hq, rfl⟩]
    have hinv : ((x : K))⁻¹ ∈ localizationAt c.A q := Algebra.subset_adjoin (Or.inr ⟨x, hxq, rfl⟩)
    have hx0 : (x : K) ≠ 0 := coe_ne_zero_of_not_mem hxq
    have e1 : (1 : K) = (⟨(x : K)⁻¹, hinv⟩ : localizationAt c.A q) • ((x : c.A) : K) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hx0).symm
    show (1 : K) ∈ (Submodule.span (localizationAt c.A q) {((x : c.A) : K)} : Set K)
    rw [SetLike.mem_coe, e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨hch, d, b, hb, hdim⟩ := exists_isPBasis_residueField_krullDim_add_eq (p := p) c.fch hxι q hxq (hK p)
  letI : Algebra c.A (localizationAt c.A q) := (Subalgebra.inclusion (le_localizationAt c.A q)).toRingHom.toAlgebra
  haveI := isLocalization_atPrime_localizationAt (Λ := Λ) (K := K) hq
  haveI : IsLocalRing (localizationAt c.A q) := IsLocalization.AtPrime.isLocalRing _ q
  let eR : Localization.AtPrime q ≃+* localizationAt c.A q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizationAt c.A q)).toRingEquiv
  let eK : q.ResidueField ≃+* ResidueField (localizationAt c.A q) := ResidueField.mapEquiv eR
  haveI : CharP (ResidueField (localizationAt c.A q)) p := charP_of_ringEquiv eK
  refine ⟨inferInstance, inferInstance, d, fun i => eK (b i), isPBasis_map_ringEquiv eK hb, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv eR]
  exact hdim

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
