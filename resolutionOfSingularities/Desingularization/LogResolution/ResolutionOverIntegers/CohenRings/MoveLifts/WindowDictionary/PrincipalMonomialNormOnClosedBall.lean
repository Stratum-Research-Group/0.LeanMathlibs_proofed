import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrimeCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall (exists_isUnitIn_mul_subprod_of_mul_eq_prod) in
theorem monomialEqUnitMulCoordProd_of_coordIsUnitOrPrime (k : Type u) [CommRing k] (hP : CoordIsUnitOrPrime k) : MonomialEqUnitMulCoordProd k := by
  intro K _ _ p _ π U c R hR m hm
  have hAle : c.A ≤ R := by
    obtain ⟨q, -, e⟩ := hR
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  set x : Fin c.n → K := fun i => ((c.xA i : c.A) : K) with hx
  obtain ⟨hmR, hm0, hmπ⟩ := hm
  have hg : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = ∏ i, x i ^ c.C.α i := by
    simp [hx]
  have hgπ : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ π R := by
    rw [c.pi R hR]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨-, N, hN⟩ := hmπ hgπ
  have hN' : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ^ N ∈ Submodule.span R ({m} : Set K) := hN
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hN'
  let L₀ : List (Fin c.n) := (List.finRange c.n).flatMap (fun i => List.replicate (c.C.α i * N) i)
  have hL₀ : (L₀.map x).prod = (∏ i, x i ^ c.C.α i) ^ N := by
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul]
    rw [Fin.prod_univ_def]
    simp only [L₀, List.map_flatMap, List.map_replicate]
    have key : ∀ l : List (Fin c.n), (l.flatMap fun a => List.replicate (c.C.α a * N) (x a)).prod =
        (l.map fun a => x a ^ (c.C.α a * N)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih, List.prod_replicate]
    exact key _
  have hαL₀ : ∀ i ∈ L₀, c.C.α i ≠ 0 := by
    intro i hi
    obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hi
    obtain ⟨hn, rfl⟩ := List.mem_replicate.1 ha
    exact left_ne_zero_of_mul hn
  have e : (r : K) * m = (L₀.map x).prod := by
    rw [hL₀, ← hg, ← hr]; rfl
  obtain ⟨u, hu, L', hL', hmu⟩ := exists_isUnitIn_mul_subprod_of_mul_eq_prod x (fun i => hAle (c.xA i).2) L₀
    (fun i hi => hP K p π U c R hR i (hαL₀ i hi)) m hmR hm0 r r.2 e
  exact ⟨u, hu, L', fun i hi => hαL₀ i (hL' i hi), hmu⟩

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def PrincipalMonomialNormConstOnClosedBall : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv V T r₀ → ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V,
    ∀ (r : NNReal) (J : IdealSheaf Λ K),
    r < 1 → (∀ R ∈ V, ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, J R = spanIn R {m}) →
    ∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q r false → untiltIdealNorm V J Q = untiltIdealNorm V J P
end

theorem principalMonomialNormConstOnClosedBall_of_finiteNormalization (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hFN : FiniteNormalization Λ)
    (hP : CoordIsUnitOrPrime Λ) : PrincipalMonomialNormConstOnClosedBall Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ _ hW P _ r J hr hJ Q hQ
  exact ClosedUnitBall.untiltIdealNorm_eq_of_inBall (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)
    (monomialEqUnitMulCoordProd_of_coordIsUnitOrPrime Λ hP) F V hW.1 P r J hr hJ Q hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
