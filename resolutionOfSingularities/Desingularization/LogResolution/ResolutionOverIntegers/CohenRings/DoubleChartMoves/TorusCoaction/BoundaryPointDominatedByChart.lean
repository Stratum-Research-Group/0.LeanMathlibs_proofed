import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NonUnitsIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousOutside
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


open scoped BigOperators

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LocalizationAdjoinInverse

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.one_not_mem_spanIn_of_subset_nonUnitsIn {A : Subalgebra Λ K} {Q : Ideal A} (hQ : Q.IsPrime) {S : Set K}
    (hS : S ⊆ nonUnitsIn (localizationAt A Q)) : (1 : K) ∉ spanIn (localizationAt A Q) S := by
  intro h1
  have key : ∀ y ∈ Submodule.span (localizationAt A Q) S, y ∈ nonUnitsIn (localizationAt A Q) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS hy
    | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
    | add a b _ _ ha hb =>
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.add_mem_nonUnitsIn hQ ha hb
    | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.mul_mem_nonUnitsIn hQ r.2 ha
  exact (key 1 h1).2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.idealSheaf_apply_subset {W : PointSpace Λ K} (hW : IsNormalVariety W) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal W J) {R : Subalgebra Λ K}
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
  | mem y hy =>
    obtain ⟨q, -, rfl⟩ := hRA
    exact Algebra.subset_adjoin (Or.inl (hS hy))
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.pullback_subset_nonUnitsIn {W : PointSpace Λ K} (hW : IsNormalVariety W) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal W J) {z : Subalgebra Λ K}
    (h1 : (1 : K) ∉ pullback W J z) : pullback W J z ⊆ nonUnitsIn z := by
  have hsub : pullback W J z ⊆ z := by
    intro x hx
    change x ∈ Submodule.span z _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨R', hR', hd, hy⟩ := hy
      exact hd.1 (idealSheaf_apply_subset hW hJ hR' hy)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha
  intro x hx
  refine ⟨hsub hx, fun hu => h1 ?_⟩
  show (1 : K) ∈ Submodule.span z {f | ∃ R ∈ W, Dominates z R ∧ f ∈ J R}
  have : (⟨x⁻¹, hu.2.2⟩ : z) • x ∈ Submodule.span z {f | ∃ R ∈ W, Dominates z R ∧ f ∈ J R} :=
    Submodule.smul_mem _ _ hx
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  simpa [inv_mul_cancel₀ hu.2.1] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.not_mem_of_inv_mem_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {x : K} (hx : x ∈ A) (hx0 : x ≠ 0)
    (hi : x⁻¹ ∈ localizationAt A P) : (⟨x, hx⟩ : A) ∉ P := fun hxP => by
  obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hP).1 hi
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
  have : b = ⟨x, hx⟩ * a := Subtype.ext (by
    show (b : K) = x * a
    rw [eq_div_iff hb0] at e; rw [← e, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul])
  exact hb (this ▸ P.mul_mem_right _ hxP)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.one_mem_spanIn_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {x : K} (hx : x ∈ A) :
    (1 : K) ∈ spanIn (localizationAt A P) {x} ↔ (⟨x, hx⟩ : A) ∉ P := by
  constructor
  · intro h1
    obtain ⟨a, ha⟩ :=
      Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span (localizationAt A P) {x} from h1)
    rw [Subalgebra.smul_def] at ha
    have hx0 : x ≠ 0 := by rintro rfl; simp at ha
    have hinv : x⁻¹ = (a : K) := by
      rw [smul_eq_mul] at ha; exact (eq_inv_of_mul_eq_one_left ha).symm
    exact not_mem_of_inv_mem_localizationAt hP hx hx0 (hinv ▸ a.2)
  · intro hxP
    have hx0 : x ≠ 0 := fun h => hxP (by rw [show (⟨x, hx⟩ : A) = 0 from Subtype.ext h]; exact P.zero_mem)
    refine Submodule.mem_span_singleton.2 ⟨⟨x⁻¹, Algebra.subset_adjoin (Or.inr ⟨⟨x, hx⟩, hxP, rfl⟩)⟩, ?_⟩
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hx0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.localizationAt_mem_spec_adjoinInverse {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {h : K} (hh : h ∈ A)
    (hhP : (⟨h, hh⟩ : A) ∉ P) : localizationAt A P ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h) := by
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.localizationAt_mem_spec_of_le hP (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    (Algebra.adjoin_le ?_)
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (Or.inr ⟨⟨h, hh⟩, hhP, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.not_mem_of_localizationAt_mem_spec_adjoinInverse {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {g : K} (hg : g ∈ A)
    (hg0 : g ≠ 0) (h : localizationAt A P ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A g)) : (⟨g, hg⟩ : A) ∉ P := by
  obtain ⟨Q', -, e⟩ := h
  have : g⁻¹ ∈ localizationAt A P := by
    rw [e]; exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
  exact not_mem_of_inv_mem_localizationAt hP hg hg0 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LocalizationAdjoinInverse.exists_isPrime_mem_iff_of_quotientEquiv {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {Ib : Ideal B} (κ : (A ⧸ I) ≃+* (B ⧸ Ib))
    (Pb : Ideal B) (hPb : Pb.IsPrime) (hle : Ib ≤ Pb) :
    ∃ Q : Ideal A, Q.IsPrime ∧ I ≤ Q ∧
      ∀ a b, κ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk Ib b → (a ∈ Q ↔ b ∈ Pb) := by
  have hmap : (Pb.map (Ideal.Quotient.mk Ib)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle)
  refine ⟨(Pb.map (Ideal.Quotient.mk Ib)).comap ((κ : (A ⧸ I) →+* (B ⧸ Ib)).comp (Ideal.Quotient.mk I)),
    Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    exact zero_mem _
  · intro a b hab
    rw [Ideal.mem_comap, RingHom.comp_apply, RingEquiv.coe_toRingHom, hab]
    exact Ideal.mem_quotient_iff_mem hle

end LocalizationAdjoinInverse

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.boundaryPointDominatedByChart {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : BoundaryPointDominatedByChart Vp Λ kb := by
  classical
  intro red mt t KV _ _ _ j F FV V TD ek m CD hS hcov z hz hzb
  obtain ⟨-, -, -, hXV, -⟩ := hS
  obtain ⟨-, -, -, -, hup, -, hpullA, hpullB, hpullι, -, -, -, -, hXA, -, -, hXb, -⟩ := TD.clauses
  have hz' : z ∈ FV.X := hXV ▸ hz
  obtain ⟨R, hR, hι1, hι2⟩ := hup z hz'
  have hR' := hR
  rw [hXA] at hR'
  obtain ⟨Q, hQ, hRQ⟩ := hR'
  have hRb : (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π R := by
    rw [hpullι R hR z hz' hι1 hι2, hRQ]
    apply LocalizationAdjoinInverse.one_not_mem_spanIn_of_subset_nonUnitsIn hQ
    rintro _ ⟨x, hx, rfl⟩
    rw [← hRQ]
    exact hι2 x (LocalizationAdjoinInverse.pullback_subset_nonUnitsIn FV.var FV.idl hzb hx)
  let xA : TD.AA := ∏ i, TD.XA i ^ TD.α i
  have hxA : ((xA : TD.AA) : TD.Kh) = ∏ i, TD.coord i ^ TD.α i := by simp [xA]
  have hxQ : xA ∈ Q := by
    by_contra hn
    apply hRb
    rw [hpullA R hR, ← hxA, hRQ, LocalizationAdjoinInverse.one_mem_spanIn_localizationAt_iff hQ xA.2]
    exact hn
  have hIQ : Ideal.span {xA} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hxQ
  obtain ⟨Pb, hPb, hIbP, hcorr⟩ := LocalizationAdjoinInverse.exists_isPrime_mem_iff_of_quotientEquiv TD.residueEquiv.symm Q hQ hIQ
  let xb : TD.AAb := ∏ i, TD.XbA i ^ TD.α i
  have hxb : ((xb : TD.AAb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by simp [xb]
  have hxbP : xb ∈ Pb := hIbP (Ideal.subset_span rfl)
  have hRbX : localizationAt TD.AAb Pb ∈ TD.T.Fb.X := by rw [hXb]; exact ⟨Pb, hPb, rfl⟩
  have hRbb : (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π (localizationAt TD.AAb Pb) := by
    rw [hpullB _ hRbX, ← hxb, LocalizationAdjoinInverse.one_mem_spanIn_localizationAt_iff hPb xb.2]
    exact fun h => h hxbP
  obtain ⟨a, ha⟩ := hcov _ hRbX hRbb
  rw [(CD a).hRb] at ha
  have hbP : (CD a).hb ∉ Pb := LocalizationAdjoinInverse.not_mem_of_localizationAt_mem_spec_adjoinInverse hPb (CD a).hb.2 (CD a).hb_ne ha
  have hgQ : (CD a).g ∉ Q := by
    intro hg
    apply hbP
    refine (hcorr (CD a).hb (CD a).g ?_).2 hg
    rw [← (CD a).hκ, RingEquiv.symm_apply_apply]
  refine ⟨a, R, ?_, hι1, hι2⟩
  rw [(CD a).hR, hRQ]
  exact LocalizationAdjoinInverse.localizationAt_mem_spec_adjoinInverse hQ (CD a).g.2 hgQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
