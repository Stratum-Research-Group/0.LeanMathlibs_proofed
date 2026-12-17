import Desingularization.SemistableReduction.InitialFrames.NormPreservingFiberCoords
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_evalAt_lt_one_of_mem_openDisc [CompleteSpace Q] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (h0 : constantCoeff f = 0) {a : Fin j → Q}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 f := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]
      positivity
    · have : 1 ≤ J.degree := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one]
      exact hf J
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ zero_le_one hfil
  linarith

lemma evalAt_eq_iff_rel_of_encard_eq (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (N : ℕ)
    (hWD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m))
    (hfib : ∀ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = z m}.encard = N)
    (hcls : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → {a' | R a a'}.encard = N)
    (hsub : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) → R a a')
    (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) ↔ R a a' := by
  refine ⟨hsub a a' ha ha', fun h => ?_⟩
  set F := {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (W m) = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m)) m} with hFdef
  have hF : F.encard = N := hfib _ (hWD a ha)
  have hFC : F ⊆ {b | R a b} := fun b hb => hsub a b ha hb.1 (fun m => (hb.2 m).symm)
  have hfinF : F.Finite := Set.finite_of_encard_eq_coe hF
  have heq := hfinF.eq_of_subset_of_encard_le hFC (by rw [hF, hcls a ha])
  have : a' ∈ F := heq ▸ h
  exact fun m => (this.2 m).symm

lemma forall_rel_of_evalTsum_eq_of_encard_eq_one (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hWD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m))
    (hfib : ∀ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = z m}.encard = 1)
    (hrefl : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → R a a) :
    ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) → R a a' := by
  intro a a' ha ha' h
  have h1 := hfib _ (hWD a ha)
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
  have hA : a ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha, fun m => rfl⟩
  have hA' : a' ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha', fun m => (h m).symm⟩
  rw [Set.mem_singleton_iff] at hA hA'
  rw [hA, ← hA']
  exact hrefl a' ha'

lemma encard_setOf_rel_eq_of_bijective (R R1 : (Fin j → Q) → (Fin j → Q) → Prop) (Θ : (Fin j → Q) → Fin j → Q)
    (hΘinj : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → Θ a = Θ a' → a = a')
    (hΘsurj : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Θ a = b)
    (hR : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (R a a' ↔ R1 (Θ a) (Θ a')))
    (hRPolydisc : ∀ a a', R a a' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') (hR1D : ∀ b b', R1 b b' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b') (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    {a' | R a a'}.encard = {b | R1 (Θ a) b}.encard := by
  have himg : Θ '' {a' | R a a'} = {b | R1 (Θ a) b} := by
    ext b
    constructor
    · rintro ⟨a', h, rfl⟩
      exact (hR a a' ha (hRPolydisc a a' h)).1 h
    · intro hb
      obtain ⟨a', ha', rfl⟩ := hΘsurj b (hR1D _ _ hb)
      exact ⟨a', (hR a a' ha ha').2 hb, rfl⟩
  rw [← himg, Set.InjOn.encard_image]
  intro x hx y hy hxy
  exact hΘinj x y (hRPolydisc a x hx) (hRPolydisc a y hy) hxy

end

section
variable {p j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma evalAt_bijective_on_disc_of_isAutFixingOrigin (hTL : UniversalPolydiscs.TowerProperties.{u} p) [CharP Q p] [CompleteSpace Q] (hQ : UniversalPolydiscs.IsMaximalValuedField Q)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : UniversalPolydiscs.IsAutFixingOrigin σ) :
    (∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m)) → a = a') ∧
    (∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) = z m) := by
  obtain ⟨-, -, -, hQ'⟩ := hTL j Q hQ 0 σ (UniversalPolydiscs.IsArtinSchreierTower.base σ hσ)
  obtain ⟨-, hle, heq⟩ := hQ' Q (RingHom.id Q) (fun x => rfl)
  simp only [map_id, RingHom.id_apply, pow_zero, Nat.cast_one] at hle heq
  refine ⟨fun a a' ha ha' h => ?_, fun z hz => ?_⟩
  · exact Set.encard_le_one_iff.1 (hle fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) a a' ⟨ha, fun m => rfl⟩
      ⟨ha', fun m => (h m).symm⟩
  · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 (heq hQ.ac z hz)
    have : x ∈ ({x} : Set (Fin j → Q)) := rfl
    rw [← hx] at this
    exact ⟨x, this⟩

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
