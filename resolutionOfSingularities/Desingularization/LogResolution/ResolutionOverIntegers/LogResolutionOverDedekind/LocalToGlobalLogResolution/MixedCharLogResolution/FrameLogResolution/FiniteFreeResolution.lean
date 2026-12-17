import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open CategoryTheory Module

def HasFiniteFreeResolution (A : Type u) [CommRing A] : ℕ → (M : Type u) → [AddCommGroup M] → [Module A M] → Prop
  | 0, M, _, _ => Module.Finite A M ∧ Module.Free A M
  | n + 1, M, _, _ => ∃ (k : ℕ) (f : (Fin k → A) →ₗ[A] M),
      Function.Surjective f ∧ HasFiniteFreeResolution A n (LinearMap.ker f)

theorem HasFiniteFreeResolution.of_linearEquiv {A : Type u} [CommRing A] {M N : Type u} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    ∀ {n : ℕ}, HasFiniteFreeResolution A n M → HasFiniteFreeResolution A n N := by
  intro n
  induction n generalizing M N with
  | zero =>
    rintro ⟨h1, h2⟩
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n ih =>
    rintro ⟨k, f, hf, hK⟩
    refine ⟨k, e.toLinearMap ∘ₗ f, e.surjective.comp hf, ?_⟩
    exact ih (LinearEquiv.ofEq _ _ (LinearEquiv.ker_comp e f).symm) hK

theorem exists_hasFiniteFreeResolution_of_hasProjectiveDimensionLT {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of R M) n) : ∃ k, HasFiniteFreeResolution R k M := by
  induction n generalizing M with
  | zero =>
    have hz := isZero_of_hasProjectiveDimensionLT_zero (ModuleCat.of R M)
    have : Subsingleton M := (ModuleCat.isZero_iff_subsingleton).mp hz
    exact ⟨0, inferInstance, Module.Free.of_subsingleton R M⟩
  | succ n ih =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    rcases n with _ | n
    · have hP : Projective (ModuleCat.of R M) :=
        projective_iff_hasProjectiveDimensionLT_one.mpr h
      have : Module.Projective R M := (IsProjective.iff_projective M).mpr hP
      have : Module.Free R M := Module.free_of_flat_of_isLocalRing
      exact ⟨0, inferInstance, inferInstance⟩
    · have hS := LinearMap.shortExact_shortComplexKer hf
      have hP2 : Projective (ModuleCat.of R (Fin k → R)) :=
        (IsProjective.iff_projective (Fin k → R)).mp inferInstance
      have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mp h
      have : Module.Finite R (LinearMap.ker f) := Module.IsNoetherian.finite R _
      obtain ⟨k', hk'⟩ := ih (LinearMap.ker f) hK
      exact ⟨k' + 1, k, f, hf, hk'⟩

theorem HasFiniteFreeResolution.of_isLocalizedModule {R : Type u} [CommRing R] (S : Submonoid R) (A : Type u)
    [CommRing A] [Algebra R A] [IsLocalization S A] {M M' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M'] (f : M →ₗ[R] M')
    [IsLocalizedModule S f] : ∀ {n : ℕ}, HasFiniteFreeResolution R n M → HasFiniteFreeResolution A n M' := by
  intro n
  induction n generalizing M M' with
  | zero =>
    rintro ⟨h1, h2⟩
    have hb := IsLocalizedModule.isBaseChange S A f
    exact ⟨Module.Finite.equiv hb.equiv, Module.Free.of_equiv hb.equiv⟩
  | succ n ih =>
    rintro ⟨k, g, hg, hK⟩
    classical
    let ι : (Fin k → R) →ₗ[R] (Fin k → A) := LinearMap.compLeft (Algebra.linearMap R A) (Fin k)
    have hι : ∀ w i, ι w i = algebraMap R A (w i) := fun _ _ => rfl
    let g' : (Fin k → A) →ₗ[A] M' :=
      Fintype.linearCombination A (fun i => f (g (Pi.single i 1)))
    have hg' : ∀ w, g' (ι w) = f (g w) := by
      intro w
      simp only [g', Fintype.linearCombination_apply, hι, algebraMap_smul]
      have hw : w = ∑ i, w i • (Pi.single i 1 : Fin k → R) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      simp only [map_sum, map_smul]
    have hunit : ∀ s : S, IsUnit (algebraMap R A s) := IsLocalization.map_units A
    have hg's : Function.Surjective g' := by
      intro m'
      obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S f m'
      obtain ⟨w, rfl⟩ := hg m
      refine ⟨(hunit s).unit⁻¹.1 • ι w, ?_⟩
      rw [map_smul, hg', ← hs]
      show _ • ((s : R) • m') = m'
      rw [← algebraMap_smul A (s : R) m', smul_smul, (hunit s).val_inv_mul, one_smul]
    refine ⟨k, g', hg's, ?_⟩
    let φ : LinearMap.ker g →ₗ[R] LinearMap.ker g' :=
      { toFun := fun w => ⟨ι w, by
          rw [LinearMap.mem_ker, hg', LinearMap.mem_ker.mp w.2, map_zero]⟩
        map_add' := fun a b => by ext1; simp
        map_smul' := fun r a => by ext1; simp }
    have hφ : ∀ w, (φ w : Fin k → A) = ι w := fun _ => rfl
    have : IsLocalizedModule S φ := by
      refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
      · rw [Module.End.isUnit_iff]
        constructor
        · intro a b hab
          have hab' : (algebraMap R A s) • a = (algebraMap R A s) • b := by
            simpa [algebraMap_smul] using hab
          have := congrArg (fun z => (hunit s).unit⁻¹.1 • z) hab'
          simp only [smul_smul, (hunit s).val_inv_mul, one_smul] at this
          exact this
        · intro b
          refine ⟨(hunit s).unit⁻¹.1 • b, ?_⟩
          simp only [Module.algebraMap_end_apply]
          rw [← algebraMap_smul A (s : R), smul_smul]
          simp
      · obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite S (y : Fin k → A)
        choose w0 hw0 using ht
        have hw0' : ι w0 = (t : R) • (y : Fin k → A) := by
          funext i; simp [hι, hw0 i]
        have hfg : f (g w0) = f 0 := by
          rw [← hg', hw0', LinearMap.map_smul_of_tower, LinearMap.mem_ker.mp y.2, smul_zero, map_zero]
        obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) hfg
        rw [smul_zero, Submonoid.smul_def, ← map_smul] at hc
        refine ⟨(⟨(c : R) • w0, LinearMap.mem_ker.mpr hc⟩, c * t), ?_⟩
        ext1
        change ((c * t : S) : R) • (y : Fin k → A) = ι ((c : R) • w0)
        rw [map_smul, hw0', smul_smul, Submonoid.coe_mul]
      · have h' : ∀ i, algebraMap R A ((x₁ : Fin k → R) i) = algebraMap R A ((x₂ : Fin k → R) i) := by
          intro i
          have := congrArg (fun z : LinearMap.ker g' => (z : Fin k → A) i) h
          simpa [hφ, hι] using this
        choose c hc using fun i => IsLocalization.exists_of_eq (M := S) (h' i)
        refine ⟨∏ i, c i, ?_⟩
        ext1; funext i
        have hi : (∏ j, c j : S) = c i * ∏ j ∈ Finset.univ.erase i, c j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
        rw [hi]
        change (((c i * ∏ j ∈ Finset.univ.erase i, c j : S) : R) * (x₁ : Fin k → R) i) =
          ((c i * ∏ j ∈ Finset.univ.erase i, c j : S) : R) * (x₂ : Fin k → R) i
        rw [Submonoid.coe_mul, mul_comm (c i : R), mul_assoc, mul_assoc, hc i]
    exact ih φ hK

theorem HasFiniteFreeResolution.isStablyFree {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Projective A M] : ∀ {n : ℕ}, HasFiniteFreeResolution A n M → IsStablyFree A M := by
  intro n
  induction n generalizing M with
  | zero =>
    rintro ⟨h1, h2⟩
    infer_instance
  | succ n ih =>
    rintro ⟨k, f, hf, hK⟩
    obtain ⟨l, hl⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hex : Function.Exact (LinearMap.ker f).subtype f := by
      intro x; simp
    let e := ((hex.splitSurjectiveEquiv (LinearMap.ker f).injective_subtype) ⟨l, hl⟩).1
    have : Module.Projective A (LinearMap.ker f) :=
      Module.Projective.of_split (e.symm.toLinearMap ∘ₗ LinearMap.inl A _ M)
        (LinearMap.fst A _ M ∘ₗ e.toLinearMap) (by ext x; simp)
    have : Module.Finite A (LinearMap.ker f) :=
      Module.Finite.of_surjective (LinearMap.fst A _ M ∘ₗ e.toLinearMap)
        (fun x => ⟨e.symm (x, 0), by simp⟩)
    have hKs := ih hK
    obtain ⟨N, _, _, _, _, hfree⟩ := IsStablyFree.exist_free_prod A (LinearMap.ker f)
    have : Module.Free A (M × (LinearMap.ker f × N)) := by
      have e2 : (M × (LinearMap.ker f × N)) ≃ₗ[A] ((Fin k → A) × N) :=
        (LinearEquiv.prodAssoc A M (LinearMap.ker f) N).symm ≪≫ₗ
          ((LinearEquiv.prodComm A M (LinearMap.ker f)) ≪≫ₗ e.symm).prodCongr (LinearEquiv.refl A N)
      exact Module.Free.of_equiv e2.symm
    have : Module.Finite A (LinearMap.ker f × N) := inferInstance
    exact IsStablyFree.of_free_prod A M (LinearMap.ker f × N)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
