import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftFormCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued untiltNorm UntiltRing UntiltField)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) : spanIn R T ⊆ spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  change x ∈ Submodule.span R' T
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), h r.2⟩ : R') • y := rfl
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem pullback_pullback_subset (W X : PointSpace k K) (π : IdealSheaf k K) (R' : Subalgebra k K) :
    pullback W (pullback X π) R' ⊆ pullback X π R' := by
  intro x hx
  change x ∈ Submodule.span R' _ at hx
  have hsub : {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ pullback X π R} ⊆ (Submodule.span R' {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} : Set K) := by
    rintro f ⟨R, -, hd, hf⟩
    refine spanIn_subset_of_le hd.1 _ ?_
    change f ∈ Submodule.span R _ at hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨R₂, hR₂, hd₂, hg⟩
    exact ⟨R₂, hR₂, dominates_trans hd hd₂, hg⟩
  exact (Submodule.span_le.2 hsub) hx

theorem isU_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem eq_of_dominates {W : PointSpace k K} (hW : IsNormalVariety W) {S : Subalgebra k K} [IsLocalRing S] {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : Dominates S R) (d' : Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : Dominates O S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW.2 R hR R' hR' O (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

theorem idealSheaf_subset {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR2 := hR
  rw [e] at hR2
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR2
  obtain ⟨S, -, hS, -, eS⟩ := hJ A (hc A hA) (by rw [e]; exact Set.subset_biUnion_of_mem hA)
  rw [eS R hRA]
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem exists_isChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

end

section

theorem isUnitIn_comap_iff {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (ι : K →ₐ[k] K') (R : Subalgebra k K') (x : K) : IsUnitIn (R.comap ι) x ↔ IsUnitIn R (ι x) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff ι ι.toRingHom.injective]

variable {Vp : PerfectCompleteValuation p O}

noncomputable def tiltPointComap {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
    (ι : Kb →ₐ[kb] K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb where
  R := ζ.R.comap ι
  η := ζ.η.comp ((ι.comp (ζ.R.comap ι).val).codRestrict ζ.R (fun x => x.2)).toRingHom
  ker := by
    intro x
    rw [RingHom.comp_apply, ζ.ker]
    exact not_congr (isUnitIn_comap_iff ι ζ.R x).symm

theorem restr_tRestr {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
    (ι : Kb →ₐ[kb] K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction ι ζ (tiltPointComap ι ζ) :=
  ⟨rfl, fun _ _ _ => rfl⟩

noncomputable def untiltPointComap {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mt : ℕ} {tl : Fin mt → Λ}
    (ι : K →ₐ[Λ] K') (P : UntiltPoint Vp Λ K' tl) : UntiltPoint Vp Λ K tl where
  ξ := P.ξ
  dist := P.dist
  R := P.R.comap ι
  η := P.η.comp ((ι.comp (P.R.comap ι).val).codRestrict P.R (fun x => x.2)).toRingHom
  ker := by
    intro x
    rw [RingHom.comp_apply, P.ker]
    exact not_congr (isUnitIn_comap_iff ι P.R x).symm
  adm i := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]; exact P.adm i
  bdd c := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]; exact P.bdd c

theorem restr_uRestr {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {mt : ℕ} {tl : Fin mt → Λ}
    (ι : K →ₐ[Λ] K') (P : UntiltPoint Vp Λ K' tl) : UntiltPointRestriction.IsRestriction ι P (untiltPointComap ι P) :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem qOver_uRestr {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] {mt : ℕ} {tl : Fin mt → Λ} (ι : K →ₐ[Λ] K')
    (h1 : ∀ x : K, algebraMap K K' x = ι x) (P : UntiltPoint Vp Λ K' tl) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsImageUntiltPoint (untiltPointComap ι P) P := by
  refine ⟨rfl, fun x => by rw [h1]; rfl, fun x hx hx' => ?_⟩
  show P.η _ = P.η _
  congr 1
  exact Subtype.ext (h1 x)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.LiesUnder
