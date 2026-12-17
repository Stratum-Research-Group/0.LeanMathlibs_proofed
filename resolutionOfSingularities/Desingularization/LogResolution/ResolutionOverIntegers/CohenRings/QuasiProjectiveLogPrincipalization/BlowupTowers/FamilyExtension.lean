import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CubeTowerDominatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization



namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Set Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RationalIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization 
universe u

namespace FamilyExtension
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.FamilyExtension.hasFamilyExtension_of_existsDominatingIdealsOnCubeLevel (h : BaseGermAxioms V tb B T) {i : ℕ} (hG : ExistsDominatingIdealsOnCubeLevel V tb B T i) : HasFamilyExtension (cubeTowerGerm h) i := by
  intro n K₀ K ψ a' a I s₀ s _ _ ha hK₀ hK hle
  let _ : TopologicalSpace (CubeNormSphere T i) := CubeNormSphere.topology T i
  let F := (T.X' i).F
  let nu : StableRationalIdeal V tb B T i := ψ.num
  let de : StableRationalIdeal V tb B T i := ψ.den
  let J : StableRationalIdeal V tb B T i := I
  let S0 : CubeStableModel V tb B T i := s₀
  let S : Fin n → CubeStableModel V tb B T i := s
  let lg : CubeNormSphere T i → ℝ := fun w => logRatioNorm F nu.J de.J nu.D de.D w.1
  let PS' : IdealSheaf k (T.Kf i) → IdealSheaf k (T.Kf i) → Set (CubeNormSphere T i) := fun x y => {w | IsSeenMonomiallyAt F x y w.1}
  have isub : ∀ {x y : IdealSheaf k (T.Kf i)} {u : CubeNormSphere T i}, u ∈ interior (PS' x y) → IsSeenMonomiallyAt F x y u.1 :=
    fun {x y u} hu => interior_subset (s := PS' x y) hu
  have hlgc : Continuous lg := by exact (h.lg_cont i nu).sub (h.lg_cont i de)
  let U0 : Set (CubeNormSphere T i) := interior (PS' S0.1 nu.J) ∩ interior (PS' S0.1 de.J)
  have hU0 : IsOpen U0 := isOpen_interior.inter isOpen_interior
  have hK0U : K₀ ⊆ U0 := hK₀
  obtain ⟨b, c, hab, hbc, hca⟩ : ∃ b c : ℝ, a' < b ∧ b < c ∧ c < a :=
    ⟨a' + (a - a') / 3, a' + 2 * (a - a') / 3, by linarith, by linarith, by linarith⟩
  let E : Fin n → Set (CubeNormSphere T i) := fun l =>
    (interior (PS' (S l).1 S0.1) ∩ interior (PS' S0.1 (S l).1)) ∩ U0
  let Ul : Fin n → Set (CubeNormSphere T i) := fun l =>
    (interior (PS' (S l).1 nu.J) ∩ interior (PS' (S l).1 de.J)) ∩ (E l ∪ {w | c < lg w})
  have hUl : ∀ l, IsOpen (Ul l) := fun l =>
    (isOpen_interior.inter isOpen_interior).inter
      (((isOpen_interior.inter isOpen_interior).inter hU0).union (isOpen_lt continuous_const hlgc))
  have hCompactSubsetOpen : ∀ l, K l ⊆ Ul l := by
    intro l w hw
    refine ⟨hK l hw, ?_⟩
    rcases le_or_gt (lg w) c with h1 | h1
    · have h2 : w ∈ Desingularization.Patching.UniformizationData.sublevel (K l) ψ a := ⟨hw, show lg w ≤ a by linarith⟩
      obtain ⟨h3, h4⟩ := hle l h2
      exact Or.inl ⟨h4, hK0U h3⟩
    · exact Or.inr h1
  obtain ⟨t₀, t, ht₀, ht, c0, cl⟩ := hG n S0.1 J.J nu.J de.J (fun l => (S l).1) nu.D de.D b c
    (Subtype.val '' U0) (fun l => Subtype.val '' Ul l) S0.2 J.hJ nu.hJ de.hJ (fun l => (S l).2) nu.hD de.hD hbc
    (by rintro _ ⟨u, -, rfl⟩; exact u.2) (fun l => by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨isub hu.1, isub hu.2⟩)
    (fun l => by rintro _ ⟨u, hu, rfl⟩; exact ⟨isub hu.1.1, isub hu.1.2⟩)
    (fun l => by
      rintro _ ⟨u, hu, rfl⟩ hlw
      have hE : u ∈ E l := by
        rcases hu.2 with h1 | h1
        · exact h1
        · exact absurd hlw (not_le.2 h1)
      exact ⟨⟨u, hE.2, rfl⟩, isub hE.1.1, isub hE.1.2⟩)
  let T0 : CubeStableModel V tb B T i := ⟨t₀, ht₀⟩
  let Tl : Fin n → CubeStableModel V tb B T i := fun l => ⟨t l, ht l⟩
  refine ⟨T0, Tl, ⟨?_, ?_, ?_⟩, fun l => ⟨?_, ?_⟩⟩
  · show K₀ ⊆ interior (PS' t₀ J.J)
    exact hK0U.trans (interior_maximal (fun (u : CubeNormSphere T i) hu => (c0 u.1 ⟨u, hu, rfl⟩).1) hU0)
  · show K₀ ⊆ interior (PS' t₀ S0.1)
    exact hK0U.trans (interior_maximal (fun (u : CubeNormSphere T i) hu => (c0 u.1 ⟨u, hu, rfl⟩).2.1) hU0)
  · show K₀ ∩ interior (PS' S0.1 J.J) ⊆ interior (PS' S0.1 t₀)
    intro u hu
    have hu' : u ∈ U0 ∩ interior (PS' S0.1 J.J) := ⟨hK0U hu.1, hu.2⟩
    exact interior_maximal (fun (v : CubeNormSphere T i) (hv : v ∈ U0 ∩ interior (PS' S0.1 J.J)) => (c0 v.1 ⟨v, hv.1, rfl⟩).2.2 (isub hv.2))
      (hU0.inter (isOpen_interior (s := PS' S0.1 J.J))) hu'
  · show K l ⊆ interior (PS' (t l) J.J)
    exact (hCompactSubsetOpen l).trans (interior_maximal (fun (u : CubeNormSphere T i) hu => (cl l).1 u.1 ⟨u, hu, rfl⟩) (hUl l))
  · show Desingularization.Patching.UniformizationData.sublevel (K l) ψ a' ⊆ interior (PS' (t l) t₀) ∩ interior (PS' t₀ (t l))
    let W : Set (CubeNormSphere T i) := Ul l ∩ {w | lg w < b}
    have hW : IsOpen W := (hUl l).inter (isOpen_lt hlgc continuous_const)
    intro u hu
    have hu' : u ∈ W := ⟨hCompactSubsetOpen l hu.1, show lg u < b from lt_of_le_of_lt hu.2 hab⟩
    exact ⟨interior_maximal (fun (v : CubeNormSphere T i) (hv : v ∈ W) => ((cl l).2 v.1 ⟨v, hv.1, rfl⟩ hv.2.le).1) hW hu',
      interior_maximal (fun (v : CubeNormSphere T i) (hv : v ∈ W) => ((cl l).2 v.1 ⟨v, hv.1, rfl⟩ hv.2.le).2) hW hu'⟩
end FamilyExtension

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.baseGermHasFamilyExtension_of_existsDominatingIdeals (hG : ExistsDominatingIdealsOnCubeTower Λ p κ red sb tb φb) : BaseGermHasFamilyExtension Λ p κ red sb tb φb := by
  intro hk K _ _ _ O _ _ _ V B T h hV hB i
  exact FamilyExtension.hasFamilyExtension_of_existsDominatingIdealsOnCubeLevel h (hG hk K O V B T h hV hB i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
