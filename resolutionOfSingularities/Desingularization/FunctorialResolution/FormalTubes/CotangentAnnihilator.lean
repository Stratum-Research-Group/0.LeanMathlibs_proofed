import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

lemma exists_pow_smul_eq_zero_of_forall {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (t : R) (H : ∀ m : M, ∃ r ∈ Submonoid.powers t, r • m = 0) :
    ∃ n : ℕ, ∀ m : M, t ^ n • m = 0 := by
  have H' : ∀ m : M, ∃ n : ℕ, t ^ n • m = 0 := fun m => by
    obtain ⟨r, hr, h⟩ := H m
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hr
    exact ⟨n, h⟩
  choose e he using H'
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  refine ⟨∑ m ∈ s, e m, fun m => ?_⟩
  have hmem : m ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    have hle : e x ≤ ∑ m ∈ s, e m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, he x, smul_zero]
  | zero => exact smul_zero _
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]

private lemma h1Cotangent_finite_of_isNoetherianRing (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S] [IsNoetherianRing S] :
    Module.Finite S (Algebra.H1Cotangent R S) := by
  let P := Algebra.Presentation.ofFinitePresentation R S
  have := Algebra.Extension.Cotangent.finite P.fg_ker
  have : Module.Finite S P.toExtension.H1Cotangent :=
    Module.Finite.of_injective P.toExtension.h1Cotangentι Subtype.val_injective
  exact .of_surjective P.equivH1Cotangent.toLinearMap P.equivH1Cotangent.surjective

theorem exists_h1Cotangent_annihilator_exponent : ExistsAnnihilatorH1Cotangent.{u} := by
  intro k B _ _ _ F
  letI : Algebra (Polynomial k) B := polynomialAlgebraOf (k := k) F.parameter
  haveI := F.finiteType
  haveI := F.smooth_away_parameter
  haveI : Algebra.FinitePresentation (Polynomial k) B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (Polynomial k) B
  haveI := h1Cotangent_finite_of_isNoetherianRing (Polynomial k) B
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_forall F.parameter (M := Algebra.H1Cotangent (Polynomial k) B)
    (fun x => by
      have hx : Algebra.H1Cotangent.map (Polynomial k) (Polynomial k) B (Localization.Away F.parameter) x =
          Algebra.H1Cotangent.map (Polynomial k) (Polynomial k) B (Localization.Away F.parameter) 0 :=
        Subsingleton.elim _ _
      obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers F.parameter) hx
      exact ⟨c, c.2, by simpa [Submonoid.smul_def] using hc⟩)
  exact ⟨n, hn⟩

end Desingularization.FunctorialResolution.FormalTubes
