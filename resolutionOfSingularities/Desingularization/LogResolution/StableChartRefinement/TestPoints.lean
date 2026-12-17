import Desingularization.LogResolution.StableChartRefinement.HenselianMaps
import Desingularization.LogResolution.StableChartRefinement.GroundFieldInChartRing
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction
section
variable {K : Type u} [Field K] {γg : Subfield K} (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ : Type u} [CommRing B] {gB : Subring B} [CommRing B₀]

theorem isHenselianMap_evalPoint {R : Subring K} (hR : R ≤ v.integer) {gR : Subring R} {J : Ideal B} {κ : B₀ →+* B}
    {Pt : (B →+* F) → (R →+* F)} (hPt : IsHenselianMap gB gR J (PointExtension.valuationLtOneIdeal v R hR) κ (RingHom.id R) Pt)
    {e : ℕ} (p : (B →+* F) → Fin e → F) (p₀ : Fin e → B) (hp : ∀ i, IsPresentedFunctionWithResidue gB J (fun π => p π i) (p₀ i)) :
    IsHenselianMap gB (gR.map (C : R →+* MvPolynomial (Fin e) R)) J (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) κ C (fun π => Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := hPt
  refine ⟨eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i)), fun b a ha => ?_, fun b hb => ?_, fun c => ?_, ?_⟩
  · exact Desingularization.LogResolution.PushedBall.IsPresentedFunction.eval₂ Pt τ h1 p p₀ hp b a ha
  · have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ RingHom.ker (eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i))) :=
      Ideal.span_le.2 (by
        rintro _ ⟨r, hr, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, eval₂Hom_C]
        exact h2 r hr)
    exact this hb
  · obtain ⟨c', hc'⟩ := h3 c
    exact ⟨c', by simpa using hc'⟩
  · refine h4.imp id fun h4 hg => ?_
    obtain ⟨hg0, ι, hs, hτ, hl⟩ := h4 ((isGround_map_iff _ (C_injective _ _)).1 hg)
    let E := gR.equivMapOfInjective (C : R →+* MvPolynomial (Fin e) R) (C_injective _ _)
    have hE : ∀ c, ((E c : gR.map (C : R →+* MvPolynomial (Fin e) R)) : MvPolynomial (Fin e) R) = C (c : R) :=
      fun c => rfl
    refine ⟨hg0, ι.comp E.symm.toRingHom, hs.comp E.symm.surjective, fun c => ?_, fun π hπ => ?_⟩
    · obtain ⟨c, rfl⟩ := E.surjective c
      rw [hE, eval₂Hom_C, hτ]; simp
    · obtain ⟨θ, hθ, hb⟩ := hl π hπ
      refine ⟨θ, hθ, fun c => ?_⟩
      obtain ⟨c, rfl⟩ := E.surjective c
      rw [hE]
      simpa [Desingularization.HenselianFunctions.evalPoint] using hb c

theorem isHenselianMap_comp_C (R : Subring K) (hR : R ≤ v.integer) (m : ℕ) :
    IsHenselianMap (F := F) (groundPolynomial γg R m) (groundIn γg R) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) (PointExtension.valuationLtOneIdeal v R hR) (C : R →+* MvPolynomial (Fin m) R)
      (RingHom.id R) (fun π => π.comp C) :=
  isHenselianMap_comp_ringHom C (fun r hr => Ideal.subset_span ⟨r, hr, rfl⟩) (fun c => ⟨c, rfl⟩) rfl

theorem groundIn_map_inclusion {R R' : Subring K} (hγ : γg.toSubring ≤ R') (h : R' ≤ R) :
    (groundIn γg R').map (Subring.inclusion h) = groundIn γg R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hγ hx⟩, hx, rfl⟩

theorem groundPolynomial_map {R R' : Subring K} (hγ : γg.toSubring ≤ R') (h : R' ≤ R) {e e' : ℕ}
    (φ : MvPolynomial (Fin e') R' →+* MvPolynomial (Fin e) R) (hφ : ∀ r, φ (C r) = C (Subring.inclusion h r)) :
    (groundPolynomial γg R' e').map φ = groundPolynomial γg R e := by
  unfold groundPolynomial
  rw [← groundIn_map_inclusion hγ h, Subring.map_map, Subring.map_map]
  congr 1
  exact RingHom.ext hφ

theorem isHenselianMap_restrict {R R' : Subring K} (hR : R ≤ v.integer) (h : R' ≤ R) (hγ : γg.toSubring ≤ R') {J : Ideal B}
    {κ : B₀ →+* B} {Pt : (B →+* F) → (R →+* F)}
    (hPt : IsHenselianMap gB (groundIn γg R) J (PointExtension.valuationLtOneIdeal v R hR) κ (RingHom.id R) Pt) :
    IsHenselianMap gB (groundIn γg R') J (PointExtension.valuationLtOneIdeal v R' (h.trans hR)) κ (RingHom.id R')
      (fun π => (Pt π).comp (Subring.inclusion h)) :=
  isHenselianMap_comp hPt (isHenselianMap_comp_ringHom (Subring.inclusion h) (fun _ hb => hb) (fun c => ⟨Subring.inclusion h c, rfl⟩)
    (groundIn_map_inclusion hγ h))

def IsTestPoint (R : Subring K) {e : ℕ} (π₀ : MvPolynomial (Fin e) R →+* F) : Prop :=
  ∀ (g : Subring R) (f f' : (MvPolynomial (Fin e) R →+* F) → F), IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
    IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' → f π₀ = f' π₀ → ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = f' π

theorem eq_of_eq_at_isTestPoint (R : Subring K) (_hR : R ≤ v.integer) (_hn : IsIntegrallyClosed R) {e : ℕ}
    {f g : (MvPolynomial (Fin e) R →+* F) → F} (hf : IsPresentedFunction (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f)
    (hg : IsPresentedFunction (groundPolynomial γg R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) g)
    (π₀ : MvPolynomial (Fin e) R →+* F) (_hπ₀ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π₀) (hinj : IsTestPoint v R π₀)
    (h0 : f π₀ = g π₀) : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = g π := hinj _ f g hf hg h0
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem isAdmissible_and_isTestPoint_scaled {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {e : ℕ} {s : Fin e → F}
    (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s) (j : 𝒜.ι) (ν : 𝒜.R j) (hν : (ν : K) ≠ 0) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) ∧
      IsTestPoint v (𝒜.R j) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) := by
  refine ⟨(PointExtension.isAdmissible_and_injective_evalPoint_mul_gaussPoint 𝒜 hP hs j ν hν).1, fun g f f' hf hf' h0 => ?_⟩
  obtain ⟨p, _, _, hT⟩ := exists_isThickPBasisRing_chartRing 𝒜 𝒜.gr_fgr j
  exact IsPresentedFunction.eq_of_eq_at_gaussPoint p hT (P : K →+* F) hP s ν hν (𝒜.R_le j ν.2) hs hf hf' h0

theorem isHenselianMap_of_isLetterExtension {e : ℕ} {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T) :
    IsHenselianMap (groundPolynomial 𝒜.gr (𝒜.R j) e) (groundIn 𝒜.gr (𝒜.R i)) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (PointExtension.valuationLtOneIdeal v (𝒜.R i) (𝒜.R_le i)) C
      (RingHom.id _) T := by
  obtain ⟨⟨τ, h1, h2, h3, h4, h5⟩, -, -⟩ := hT
  refine ⟨τ, h1, fun b hb => h2 b hb, fun c => h3 c, Or.inr (isGroundLinked_groundPolynomial_groundIn (groundField_le_chartRing 𝒜 i) (groundField_le_chartRing 𝒜 j)
    (fun c => h4 c c.2) fun π hπ => ?_)⟩
  obtain ⟨θ, hθ, hb⟩ := h5 π hπ
  exact ⟨θ, hθ, fun c => hb c c.2⟩
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
