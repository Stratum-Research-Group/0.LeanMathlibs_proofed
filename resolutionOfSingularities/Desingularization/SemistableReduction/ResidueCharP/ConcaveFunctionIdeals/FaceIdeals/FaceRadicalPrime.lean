import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceQuotient
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleIdealMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapAtPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightOneLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts AddMonoidAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d m : ℕ}
variable {K : Type u} [Field K] [Algebra k K]

def termIdealOutsideFace (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (F : Set (k × (Fin r → ℤ))) :
    Ideal (monoidTermAlgebra (vk := vk) e Q y W) :=
  Ideal.span {x | ∃ q ∈ Q, q.1 ≠ 0 ∧ q ∉ F ∧ (x : K) = monomialTerm e q}

theorem isDomain_isIntegrallyClosed_quotient_termIdealOutsideFace {t : Fin m → Fin r → kˣ} {s₀ : Fin m} {F : Set (k × (Fin r → ℤ))} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (hli : LogMonomialsLinearIndependent (k := k) e (polytopeMonoid vk t) y W) (h : IsVerticalFace vk t s₀ F) :
    IsDomain (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W ⧸ termIdealOutsideFace (vk := vk) e (polytopeMonoid vk t) y W F) ∧
      IsIntegrallyClosed (monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W ⧸ termIdealOutsideFace (vk := vk) e (polytopeMonoid vk t) y W F) := by
  have hphi := PolytopeSubalgebraNormality.monomialEval_injective e _ y W hli
  let E : integralMonomialAlgebra (vk := vk) c d t ≃+* monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W :=
    (((PolytopeSubalgebraNormality.polytopeSubalgebra (vk := vk) c d t).equivMapOfInjective ((PolytopeSubalgebraNormality.monomialEval (k := k) e ⊤ y W).restrictScalars vk.integer) hphi).trans
      (Subalgebra.equivOfEq _ _ (PolytopeSubalgebraNormality.map_polytopeSubalgebra_monomialEval e t y W))).toRingEquiv
  have hE : ∀ x : integralMonomialAlgebra (vk := vk) c d t, ((E x : monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) : K) =
      PolytopeSubalgebraNormality.monomialEval (k := k) e ⊤ y W (x : AddMonoidAlgebra k (MonomialIndex r c d)) := fun x => rfl
  have hs : ∀ q : k × (Fin r → ℤ), PolytopeSubalgebraNormality.monomialEval (k := k) e ⊤ y W (single (⟨q.2, trivial⟩, 0) q.1) = monomialTerm e q := by
    intro q
    simp [PolytopeSubalgebraNormality.monomialEval, lift_single, PolytopeSubalgebraNormality.monomialHom, PolytopeSubalgebraNormality.monomial, monomialTerm, laurentMonomial, Algebra.smul_def]
  have hI : termIdealOutsideFace (vk := vk) e (polytopeMonoid vk t) y W F = (monomialIdealOutsideFace (vk := vk) c d t F).map (E : integralMonomialAlgebra (vk := vk) c d t →+* monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) := by
    rw [monomialIdealOutsideFace, Ideal.map_span, termIdealOutsideFace]
    congr 1
    ext x
    constructor
    · rintro ⟨q, hq, h0, hF, hx⟩
      exact ⟨integralSingle t (⟨q.2, trivial⟩, 0) q.1 hq, ⟨q, hq, h0, hF, rfl⟩, Subtype.ext ((hs q).trans hx.symm)⟩
    · rintro ⟨x', ⟨q, hq, h0, hF, hx'⟩, rfl⟩
      refine ⟨q, hq, h0, hF, ?_⟩
      show ((E x' : monoidTermAlgebra (vk := vk) e (polytopeMonoid vk t) y W) : K) = _
      rw [hE, hx', hs]
  obtain ⟨hD, hIC⟩ := isDomain_and_isIntegrallyClosed_quotient (c := c) (d := d) h
  let E2 := Ideal.quotientEquiv _ _ E hI
  exact ⟨E2.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E2⟩

end Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
universe u

theorem faceRadicalPrime_of_polytopeMonoidFinitelyGenerated {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk)
    (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime vk := by
  intro K _ _ π R hR C F hFQ h1 hmul hface
  have hFace : IsFace vk C.t F := ⟨hFQ, h1, hmul, hface⟩
  rcases hFace.forall_mem_or_exists_isVerticalFace with hall | ⟨s₀, hV⟩
  · exact ⟨⊤, hB.top (hB.pt hR).2.2.1, fun R' _ => ⟨fun _ => le_top, fun _ a ha h0 haF => absurd (hall a ha h0) haF⟩⟩
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  set mm : K := algebraMap k K a₀ with hm
  have hmR : mm ∈ R := R.algebraMap_mem (⟨a₀, (Valuation.mem_integer_iff _ _).2 hord.le⟩ : vk.integer)
  obtain ⟨f₀, hfA, hfU, hsub⟩ := hB.spread hRA (Set.finite_singleton mm) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA'c, hA'spec⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ spec (away A f₀) := by rw [hA'spec]; exact ⟨hRA, hfU⟩
  let π' : IdealSheaf vk K := fun R' => span R' {mm}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀Q, hord, RescaledTaylorMaps.radical_span R {mm}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' (away A f₀) R hA'c hRA' ⟨{mm}, Set.finite_singleton mm, hsub, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA'c hsA hsU.2.1
  have hRB : R ∈ spec (away (away A f₀) s) := by rw [hBspec]; exact ⟨hRA', hsU⟩
  set B := away (away A f₀) s with hBdef
  obtain ⟨-, hQ, ⟨hPB, hEt⟩, hli, -⟩ : IsLogChart π' B C.e (polytopeMonoid vk C.t) C.y C.W a₀' := hLC
  have hBR : B ≤ R := (hB.spec_iff.mp hRB).2.1
  obtain ⟨p, hp, hRp⟩ := id hRB
  have hpU : ∀ a : B, a ∈ p ↔ ¬ IsUnitIn R (a : K) := fun a => by rw [hRp, UniformizerPowers.isUnitIn_localizationAt_iff hp]; exact not_not.symm
  letI : Algebra (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
  have : Algebra.Etale (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B := hEt
  have : Algebra.FiniteType vk.integer (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) :=
    (Subalgebra.fg_iff_finiteType _).1 (LogChartsNearGoodPoints.monoidTermAlgebra_fg hM1 C.e hQ C.y C.W)
  obtain ⟨hD, hIC⟩ := isDomain_isIntegrallyClosed_quotient_termIdealOutsideFace C.e C.y C.W hli hV
  set J := (termIdealOutsideFace (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W F).map (algebraMap (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B) with hJ
  have hgen : ∀ p₁ : Ideal B, (∀ q ∈ polytopeMonoid vk C.t, q.1 ≠ 0 → q ∉ F → ∀ xB : B, (xB : K) = monomialTerm C.e q → xB ∈ p₁) → J ≤ p₁ := by
    intro p₁ hc
    rw [hJ, Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro x ⟨q, hq, h0, hF, hx⟩
    exact hc q hq h0 hF (algebraMap (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B x) hx
  have hterm : ∀ q ∈ polytopeMonoid vk C.t, q.1 ≠ 0 → q ∉ F → ∃ xB : B, (xB : K) = monomialTerm C.e q ∧ xB ∈ J := by
    intro q hq h0 hF
    exact ⟨algebraMap (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B
      ⟨monomialTerm C.e q, Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))⟩, rfl,
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨q, hq, h0, hF, rfl⟩)⟩
  have hJp : J ≤ p := hgen p fun q hq h0 hF xB hx => by
    rw [hpU, hx]
    have : monomialTerm C.e q ∈ nonunitsIn R := by
      rw [C.maxl]
      refine Submodule.subset_span (Or.inl ⟨q, hq, h0, fun hinv => hF (hface q hq _ hinv ?_), rfl⟩)
      show (q.1 * q.1⁻¹, q.2 + -q.2) ∈ F
      rw [mul_inv_cancel₀ h0, add_neg_cancel]; exact h1
    exact this.2
  have h1p : (1 : B) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  let 𝔮 : Ideal B :=
    { carrier := {a | ∃ t, t ∉ p ∧ t * a ∈ J}
      zero_mem' := ⟨1, h1p, by rw [mul_zero]; exact J.zero_mem⟩
      add_mem' := by
        rintro a b ⟨t, ht, hta⟩ ⟨t', ht', htb⟩
        refine ⟨t * t', fun h => (hp.mem_or_mem h).elim ht ht', ?_⟩
        have : t * t' * (a + b) = t' * (t * a) + t * (t' * b) := by ring
        rw [this]; exact J.add_mem (J.mul_mem_left _ hta) (J.mul_mem_left _ htb)
      smul_mem' := by
        rintro c a ⟨t, ht, hta⟩
        refine ⟨t, ht, ?_⟩
        have : t * (c • a) = c * (t * a) := by rw [smul_eq_mul]; ring
        rw [this]; exact J.mul_mem_left _ hta }
  have h𝔮p : 𝔮 ≤ p := by
    rintro a ⟨t, ht, hta⟩; exact (hp.mem_or_mem (hJp hta)).resolve_left ht
  have h𝔮 : 𝔮.IsPrime := by
    refine ⟨fun h => hp.ne_top (top_le_iff.1 (h ▸ h𝔮p)), ?_⟩
    rintro a b ⟨s', hs', hsab⟩
    obtain ⟨t, ht, h4⟩ := Desingularization.SemistableReduction.LevelSubrings.LogMonomials.exists_not_mem_mul_mem_map_of_etale vk (monoidTermAlgebra (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W) B
      (termIdealOutsideFace (vk := vk) C.e (polytopeMonoid vk C.t) C.y C.W F) p hJp a b s' hs' hsab
    exact h4.imp (fun h => ⟨t, ht, h⟩) (fun h => ⟨t, ht, h⟩)
  have hJ𝔮 : J ≤ 𝔮 := fun a ha => ⟨1, h1p, by rwa [one_mul]⟩
  have hRη : R ≤ localizationAt B 𝔮 := by rw [hRp]; exact ValuativeTest.localizationAt_le_of_le h𝔮 h𝔮p
  refine ⟨localizationAt B 𝔮, hB.mid ⟨𝔮, h𝔮, rfl⟩ hBR hRη, fun R' hR' => ?_⟩
  have hRR' : R ≤ R' := (hB.spec_iff.mp hR').2.1
  obtain ⟨p₁, hp₁, rfl⟩ := hB.trans hRB hR'
  constructor
  · intro hcond
    have hJ1 : J ≤ p₁ := hgen p₁ fun q hq h0 hF xB hx => by
      by_contra hn
      refine hcond q hq h0 hF ?_
      rw [← hx]; exact (UniformizerPowers.isUnitIn_localizationAt_iff hp₁ xB).2 hn
    have hp1p : p₁ ≤ p := fun a ha =>
      (hpU a).2 fun hU => (UniformizerPowers.isUnitIn_localizationAt_iff hp₁ a).1 ⟨hRR' hU.1, hU.2.1, hRR' hU.2.2⟩ ha
    refine ValuativeTest.localizationAt_le_of_le h𝔮 ?_
    rintro a ⟨t, ht, hta⟩
    exact (hp₁.mem_or_mem (hJ1 hta)).resolve_left fun h => ht (hp1p h)
  · intro hle q hq h0 hF hU
    obtain ⟨xB, hx, hxJ⟩ := hterm q hq h0 hF
    have hU' : IsUnitIn (localizationAt B 𝔮) (xB : K) := by
      rw [hx]; exact ⟨hle hU.1, hU.2.1, hle hU.2.2⟩
    exact (UniformizerPowers.isUnitIn_localizationAt_iff h𝔮 xB).1 hU' (hJ𝔮 hxJ)

theorem faceRadicalPrime_of_logChartNearGoodPoint {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime vk := faceRadicalPrime_of_polytopeMonoidFinitelyGenerated vk hB hG Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
