import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.ProjectiveDimensionOfRegular

universe u

open CategoryTheory IsLocalRing

section

variable {R : Type u} [CommRing R]

lemma withBot_lt_of_add_one_lt (a : WithBot ℕ∞) (n : ℕ)
    (h : a + 1 < ((n + 1 : ℕ) : WithBot ℕ∞)) : a < (n : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe t =>
    induction t using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((n : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 :=
        add_le_add_left (WithBot.coe_le_coe.mpr le_top) 1
      exact absurd h (not_lt.mpr (by exact_mod_cast h2))
    | coe m =>
      have h3 : ((m + 1 : ℕ) : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have h4 : m + 1 < n + 1 := by exact_mod_cast h3
      exact_mod_cast (by omega : m < n)

lemma shortExact_of_exact {M N L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup L] [Module R L] (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero).ShortExact where
  exact := ModuleCat.shortComplex_exact _ hfg
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

lemma projective_of_moduleProjective (M : Type u) [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Projective (ModuleCat.of R M) :=
  (IsProjective.iff_projective M).mp inferInstance

lemma hasProjectiveDimensionLT_of_subsingleton (M : Type u) [AddCommGroup M] [Module R M]
    [Subsingleton M] (n : ℕ) : HasProjectiveDimensionLT (ModuleCat.of R M) n := by
  have : HasProjectiveDimensionLT (ModuleCat.of R M) 0 :=
    ((ModuleCat.isZero_iff_subsingleton).mpr inferInstance).hasProjectiveDimensionLT_zero
  exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le _)

lemma hasProjectiveDimensionLT_two_pi_quotient_span_singleton (x : R) (hx : IsSMulRegular R x) (k : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of R (Fin k → R ⧸ Ideal.span {x})) 2 := by
  let I : Ideal R := Ideal.span {x}
  let f : (Fin k → R) →ₗ[R] (Fin k → R) := x • LinearMap.id
  let g : (Fin k → R) →ₗ[R] (Fin k → R ⧸ I) := LinearMap.pi fun i => I.mkQ ∘ₗ LinearMap.proj i
  have hf : Function.Injective f := by
    intro v w hvw
    funext i
    have := congrFun hvw i
    simp only [f, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at this
    exact hx this
  have hg : Function.Surjective g := by
    intro w
    refine ⟨fun i => (Ideal.Quotient.mk_surjective (w i)).choose, ?_⟩
    funext i
    simp only [g, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, Submodule.mkQ_apply]
    exact (Ideal.Quotient.mk_surjective (w i)).choose_spec
  have hfg : Function.Exact f g := by
    intro v
    constructor
    · intro hv
      have hi : ∀ i, ∃ c : R, x * c = v i := by
        intro i
        have := congrFun hv i
        simp only [g, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
          Function.eval, Submodule.mkQ_apply, Pi.zero_apply] at this
        have hm : v i ∈ I := (Submodule.Quotient.mk_eq_zero I).mp this
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
        exact ⟨c, by rw [mul_comm]; exact hc⟩
      refine ⟨fun i => (hi i).choose, ?_⟩
      funext i
      simp only [f, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
      exact (hi i).choose_spec
    · rintro ⟨w, rfl⟩
      funext i
      simp only [f, g, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
        Function.eval, Submodule.mkQ_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero I).mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
  have hS := shortExact_of_exact f g hf hg hfg
  have : Projective (ModuleCat.of R (Fin k → R)) := projective_of_moduleProjective _
  exact hS.hasProjectiveDimensionLT_X₃ 1 (inferInstance) (inferInstance)

end

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem hasProjectiveDimensionLT_succ_of_quotient (x : R) (hx : IsSMulRegular R x) :
    ∀ (n : ℕ) (L : Type u) [AddCommGroup L] [Module (R ⧸ Ideal.span {x}) L] [Module R L]
      [IsScalarTower R (R ⧸ Ideal.span {x}) L] [Module.Finite (R ⧸ Ideal.span {x}) L],
      HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) L) n →
        HasProjectiveDimensionLT (ModuleCat.of R L) (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L _ _ _ _ _ h
  match n, ih, h with
  | 0, _, h =>
    have hz : Limits.IsZero (ModuleCat.of (R ⧸ Ideal.span {x}) L) :=
      (hasProjectiveDimensionLT_zero_iff_isZero (X := ModuleCat.of (R ⧸ Ideal.span {x}) L)).mp h
    have : Subsingleton L := (ModuleCat.isZero_iff_subsingleton).mp hz
    exact hasProjectiveDimensionLT_of_subsingleton L _
  | 1, _, h =>
    have hP : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) L) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective (R ⧸ Ideal.span {x}) L := (IsProjective.iff_projective L).mpr hP
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' (R ⧸ Ideal.span {x}) L
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
    let ret : Retract (ModuleCat.of R L) (ModuleCat.of R (Fin k → R ⧸ Ideal.span {x})) :=
      { i := ModuleCat.ofHom (g.restrictScalars R)
        r := ModuleCat.ofHom (f.restrictScalars R)
        retract := by
          ext y
          simpa using LinearMap.congr_fun hg y }
    have := hasProjectiveDimensionLT_two_pi_quotient_span_singleton x hx k
    exact ret.hasProjectiveDimensionLT 2
  | m + 2, ih, h =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' (R ⧸ Ideal.span {x}) L
    have hShortExact := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (Fin k → R ⧸ Ideal.span {x})) :=
      projective_of_moduleProjective _
    have hK : HasProjectiveDimensionLT
        (ModuleCat.of (R ⧸ Ideal.span {x}) (LinearMap.ker f)) (m + 1) :=
      (hShortExact.hasProjectiveDimensionLT_X₃_iff m hP).mp h
    have hKR : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (m + 1 + 1) :=
      ih (m + 1) (by omega) (LinearMap.ker f) hK
    have hSR := shortExact_of_exact ((LinearMap.ker f).subtype.restrictScalars R)
      (f.restrictScalars R) (LinearMap.ker f).injective_subtype hf
      (LinearMap.exact_subtype_ker_map f)
    have : HasProjectiveDimensionLT (ModuleCat.of R (Fin k → R ⧸ Ideal.span {x})) 2 :=
      hasProjectiveDimensionLT_two_pi_quotient_span_singleton x hx k
    have h2 : HasProjectiveDimensionLT (ModuleCat.of R (Fin k → R ⧸ Ideal.span {x})) (m + 2 + 1) :=
      hasProjectiveDimensionLT_of_ge _ 2 (m + 2 + 1) (by omega)
    exact hSR.hasProjectiveDimensionLT_X₃ (m + 2) hKR h2

end

section

theorem hasProjectiveDimensionLT_of_spanFinrank_maximalIdeal_eq : ∀ (e : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (maximalIdeal R).spanFinrank = e → ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      HasProjectiveDimensionLT M (e + 1) := by
  intro e
  induction e with
  | zero =>
    intro R _ _ he M _
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp he
    have hfield : IsField R := isField_iff_maximalIdeal_eq.mpr hbot
    let _ := hfield.toField
    have : Module.Free R M := Module.Free.of_divisionRing R M
    have : Module.Projective R M := Module.Projective.of_free
    have : Projective M := (IsProjective.iff_projective M).mp this
    infer_instance
  | succ e ih =>
    intro R _ _ he M _
    have hsq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
      intro h
      have h0 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R h
      rw [h0] at he
      simp at he
    obtain ⟨x, hx, hx2⟩ : ∃ x, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 := by
      by_contra hc
      push Not at hc
      exact hsq fun y hy => hc y hy
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hx
    have hSreg := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
    have hSe : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = e := by
      obtain ⟨h1, h2⟩ :=
        Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_quotient_eq_and_ringKrullDim_add_one
          R hx hx2
      have h3 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
      rw [he] at h3
      rw [← h1, ← h3] at h2
      have h4 : (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) =
          ((e + 1 : ℕ) : WithBot ℕ∞) := by push_cast; exact h2
      have h5 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = e + 1 := by
        exact_mod_cast h4
      omega
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hShortExact := LinearMap.shortExact_shortComplexKer hf
    have hF : Projective (ModuleCat.of R (Fin k → R)) := projective_of_moduleProjective _
    suffices hN : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (e + 1) by
      have : HasProjectiveDimensionLT (ModuleCat.of R (Fin k → R)) (e + 1 + 1) :=
        hasProjectiveDimensionLT_of_ge _ 1 (e + 1 + 1) (by omega)
      exact hShortExact.hasProjectiveDimensionLT_X₃ (e + 1) hN this
    set N := LinearMap.ker f with hNdef
    by_cases hN0 : Subsingleton N
    · exact hasProjectiveDimensionLT_of_subsingleton N _
    rw [not_subsingleton_iff_nontrivial] at hN0
    have hreg : IsSMulRegular N x := by
      intro a b hab
      apply Subtype.ext
      funext i
      have := congrArg (fun z : N => (z : Fin k → R) i) hab
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hx0 this
    let L := N ⧸ (Ideal.span {x} • (⊤ : Submodule R N))
    have hLfin : Module.Finite (R ⧸ Ideal.span {x}) L :=
      Module.Finite.of_restrictScalars_finite R _ _
    have hLS : HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) L) (e + 1) :=
      ih (R ⧸ Ideal.span {x}) hSe (ModuleCat.of (R ⧸ Ideal.span {x}) L)
    have hregR : IsSMulRegular R x := by
      intro a b hab
      exact mul_left_cancel₀ hx0 hab
    have hLR : HasProjectiveDimensionLT (ModuleCat.of R L) (e + 1 + 1) :=
      hasProjectiveDimensionLT_succ_of_quotient x hregR (e + 1) L hLS
    let eqv : L ≃ₗ[R] QuotSMulTop x N :=
      Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)
    have hQ : HasProjectiveDimensionLT (ModuleCat.of R (QuotSMulTop x N)) (e + 1 + 1) :=
      hasProjectiveDimensionLT_of_iso eqv.toModuleIso _
    have hpd := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of R N) x hreg hx
    have hlt : projectiveDimension (ModuleCat.of R (QuotSMulTop x N)) <
        ((e + 1 + 1 : ℕ) : WithBot ℕ∞) :=
      projectiveDimension_lt_iff.mpr hQ
    rw [hpd] at hlt
    exact projectiveDimension_lt_iff.mp (withBot_lt_of_add_one_lt _ _ hlt)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.ProjectiveDimensionOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open CategoryTheory

theorem hasProjectiveDimensionLT_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    HasProjectiveDimensionLT M ((IsLocalRing.maximalIdeal R).spanFinrank + 1) :=
  ProjectiveDimensionOfRegular.hasProjectiveDimensionLT_of_spanFinrank_maximalIdeal_eq _ R rfl M

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
