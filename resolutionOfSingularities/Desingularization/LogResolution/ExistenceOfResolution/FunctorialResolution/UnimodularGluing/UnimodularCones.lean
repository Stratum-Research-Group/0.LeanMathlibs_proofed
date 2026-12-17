import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.GordanLemma
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.UnimodularCones
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.grothendieckGroup_finite_free (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) : Module.Finite ℤ (Additive (GrothendieckGroup M)) ∧
    Module.Free ℤ (Additive (GrothendieckGroup M)) := by
  have : Group.FG (GrothendieckGroup M) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.grothendieckGroup_fg hM
  have hfin : Module.Finite ℤ (Additive (GrothendieckGroup M)) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.IsTorsionFree ℤ (Additive (GrothendieckGroup M)) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r m h
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have h1 : (Additive.toMul m) ^ r = 1 := by
        have := congrArg Additive.toMul h
        simpa using this
      have h2 : (Additive.toMul m) ^ r.natAbs = 1 := by
        rcases Int.natAbs_eq r with e | e
        · rw [e] at h1
          simpa using h1
        · rw [e] at h1
          simpa using h1
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eq_one_of_pow_eq_one hM (Int.natAbs_pos.2 hr) h2
      have e2 : m = Additive.ofMul (Additive.toMul m) := rfl
      rw [e2, this]
      rfl
  obtain ⟨k, b⟩ :=
    Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive (GrothendieckGroup M))
  exact ⟨hfin, Module.Free.of_basis b⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm (u : M →* Multiplicative ℕ) : Module.Dual ℤ (Additive (GrothendieckGroup M)) :=
  (MonoidHom.toAdditiveLeft (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u)).toIntLinearMap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm_apply (u : M →* Multiplicative ℕ) (x : Additive (GrothendieckGroup M)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm u x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (Additive.toMul x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_unimodular_cone (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {k : ℕ} (ρ : Fin k → (M →* Multiplicative ℕ))
    (hind : ∀ c : Fin k → ℤ, (∀ g, ∑ j, c j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g = 0) → c = 0)
    (hspan : ∀ L : GrothendieckGroup M →* Multiplicative ℤ, ∃ a : Fin k → ℤ,
      ∀ g, Multiplicative.toAdd (L g) = ∑ j, a j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g) :
    ∃ e : Fin k → GrothendieckGroup M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e ρ ∧ Module.finrank ℤ (Additive (GrothendieckGroup M)) = k := by
  classical
  obtain ⟨hfin, hfree⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.grothendieckGroup_finite_free hM
  set φ : Fin k → Module.Dual ℤ (Additive (GrothendieckGroup M)) := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm (ρ j) with hφ
  have hli : LinearIndependent ℤ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := hind c (fun g => by
      have h := LinearMap.congr_fun hc (Additive.ofMul g)
      rw [LinearMap.sum_apply] at h
      simpa [hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm_apply] using h)
    intro i
    rw [this]
    rfl
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range φ) := by
    intro ψ _
    obtain ⟨a, ha⟩ := hspan (MonoidHom.toAdditiveLeft.symm ψ.toAddMonoidHom)
    have he : ψ = ∑ j, a j • φ j := by
      ext x
      rw [LinearMap.sum_apply]
      have := ha (Additive.toMul x)
      simp only [hφ, LinearMap.smul_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.dualForm_apply, smul_eq_mul]
      rw [← this]
      rfl
    rw [he]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  set bφ := Module.Basis.mk hli hsp
  set eb := bφ.dualBasis.map (Module.evalEquiv ℤ (Additive (GrothendieckGroup M))).symm
  refine ⟨fun i => Additive.toMul (eb i),
    ⟨fun g => ⟨fun i => eb.repr (Additive.ofMul g) i, ?_⟩, fun i j => ?_⟩, ?_⟩
  · have h := congrArg Additive.toMul (eb.sum_repr (Additive.ofMul g))
    rw [toMul_sum] at h
    simp only [toMul_zsmul, toMul_ofMul] at h
    exact h.symm
  · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) (Additive.toMul (eb i)) = φ j (eb i) := rfl
    rw [h1]
    have h2 : φ j (eb i) = bφ.dualBasis i (bφ j) := by
      rw [Module.Basis.mk_apply]
      simp only [eb, Module.Basis.map_apply]
      exact Module.apply_evalEquiv_symm_apply ℤ _ (φ j) (bφ.dualBasis i)
    rw [h2, Module.Basis.dualBasis_apply_self]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  · rw [Module.finrank_eq_card_basis eb, Fintype.card_fin]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.UnimodularCones
