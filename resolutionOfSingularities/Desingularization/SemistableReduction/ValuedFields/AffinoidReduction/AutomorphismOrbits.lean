import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IdealMembership
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma eval_mem_disk [CompleteSpace Q] {f : series j Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (h0 : constantCoeff f = 0) {a : Fin j → Q}
    (ha : IsInDomain a) : ‖evalAt a f‖ < 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hfil : filtration ρ 1 1 f := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]
      positivity
    · have hdeg : 1 ≤ J.degree :=
        Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one]
      exact hf J
  have hlt := norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ zero_le_one hfil
  linarith

lemma mem_fiber_iff_of_card (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → series j Q) (N : ℕ)
    (hWD : ∀ a, IsInDomain a → IsInDomain fun m => evalAt a (W m))
    (hfib : ∀ z : Fin j → Q, IsInDomain z → {a | IsInDomain a ∧ ∀ m, evalAt a (W m) = z m}.encard = N)
    (hcls : ∀ a, IsInDomain a → {a' | R a a'}.encard = N)
    (hsub : ∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (W m) = evalAt a' (W m)) → R a a')
    (a a' : Fin j → Q) (ha : IsInDomain a) (ha' : IsInDomain a') :
    (∀ m, evalAt a (W m) = evalAt a' (W m)) ↔ R a a' := by
  refine ⟨hsub a a' ha ha', fun h => ?_⟩
  set F := {b | IsInDomain b ∧ ∀ m, evalAt b (W m) = (fun m => evalAt a (W m)) m} with hFdef
  have hF : F.encard = N := hfib _ (hWD a ha)
  have hFC : F ⊆ {b | R a b} := fun b hb => hsub a b ha hb.1 (fun m => (hb.2 m).symm)
  have hfinF : F.Finite := Set.finite_of_encard_eq_coe hF
  have heq := hfinF.eq_of_subset_of_encard_le hFC (by rw [hF, hcls a ha])
  have hmem : a' ∈ F := heq ▸ h
  exact fun m => (hmem.2 m).symm

lemma hasSubst_of_eq_one (R : (Fin j → Q) → (Fin j → Q) → Prop) (W : Fin j → series j Q)
    (hWD : ∀ a, IsInDomain a → IsInDomain fun m => evalAt a (W m))
    (hfib : ∀ z : Fin j → Q, IsInDomain z → {a | IsInDomain a ∧ ∀ m, evalAt a (W m) = z m}.encard = 1)
    (hrefl : ∀ a, IsInDomain a → R a a) :
    ∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (W m) = evalAt a' (W m)) → R a a' := by
  intro a a' ha ha' h
  have h1 := hfib _ (hWD a ha)
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h1
  have hA : a ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha, fun m => rfl⟩
  have hA' : a' ∈ ({x} : Set (Fin j → Q)) := hx ▸ ⟨ha', fun m => (h m).symm⟩
  rw [Set.mem_singleton_iff] at hA hA'
  rw [hA, ← hA']
  exact hrefl a' ha'

lemma encard_orbit (R R1 : (Fin j → Q) → (Fin j → Q) → Prop) (Θ : (Fin j → Q) → Fin j → Q)
    (hΘinj : ∀ a a', IsInDomain a → IsInDomain a' → Θ a = Θ a' → a = a')
    (hΘsurj : ∀ b, IsInDomain b → ∃ a, IsInDomain a ∧ Θ a = b)
    (hR : ∀ a a', IsInDomain a → IsInDomain a' → (R a a' ↔ R1 (Θ a) (Θ a')))
    (hRInDomain : ∀ a a', R a a' → IsInDomain a') (hR1D : ∀ b b', R1 b b' → IsInDomain b') (a : Fin j → Q) (ha : IsInDomain a) :
    {a' | R a a'}.encard = {b | R1 (Θ a) b}.encard := by
  have himg : Θ '' {a' | R a a'} = {b | R1 (Θ a) b} := by
    ext b
    constructor
    · rintro ⟨a', h, rfl⟩
      exact (hR a a' ha (hRInDomain a a' h)).1 h
    · intro hb
      obtain ⟨a', ha', rfl⟩ := hΘsurj b (hR1D _ _ hb)
      exact ⟨a', (hR a a' ha ha').2 hb, rfl⟩
  rw [← himg, Set.InjOn.encard_image]
  intro x hx y hy hxy
  exact hΘinj x y (hRInDomain a x hx) (hRInDomain a y hy) hxy

end

section
variable {k : Type u} [Field k] {p j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma aut_permutes_points (hTL : HullDynamics.towerOfExtensions.{u} p) [CharP Q p] [CompleteSpace Q] (hQ : HullDynamics.IsMaximallyComplete Q)
    {σ : Fin j → series j Q} (hσ : HullDynamics.autIdentityComponent σ) :
    (∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (σ m) = evalAt a' (σ m)) → a = a') ∧
    (∀ z, IsInDomain z → ∃ a, IsInDomain a ∧ ∀ m, evalAt a (σ m) = z m) := by
  obtain ⟨-, -, -, hQ'⟩ := hTL j Q hQ 0 σ (HullDynamics.IsTower.base σ hσ)
  obtain ⟨-, hle, heq⟩ := hQ' Q (RingHom.id Q) (fun x => rfl)
  simp only [map_id, RingHom.id_apply, pow_zero, Nat.cast_one] at hle heq
  refine ⟨fun a a' ha ha' h => ?_, fun z hz => ?_⟩
  · exact Set.encard_le_one_iff.1 (hle fun m => evalAt a (σ m)) a a' ⟨ha, fun m => rfl⟩
      ⟨ha', fun m => (h m).symm⟩
  · obtain ⟨x, hx⟩ := Set.encard_eq_one.1 (heq hQ.ac z hz)
    have hmem : x ∈ ({x} : Set (Fin j → Q)) := rfl
    rw [← hx] at hmem
    exact ⟨x, hmem⟩

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
