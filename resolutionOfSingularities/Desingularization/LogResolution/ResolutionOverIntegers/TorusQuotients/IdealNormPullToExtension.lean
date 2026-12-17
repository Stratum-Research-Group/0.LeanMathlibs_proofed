import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u

theorem dominates_trans {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R₁ R₂ R₃ : Subalgebra k K}
    (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem pullToExtensionTrans_of_varietyProperties (k : Type u) [CommRing k] (hV : VarietyProperties k) : PullToExtensionTrans k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ X₀ X' J R'' hX₀ hlies hloc hex
  obtain ⟨R', hR', hd'⟩ := hex
  have hdd : ∀ R₁' : Subalgebra k K', Dominates (comapBase R'') R₁' → ∀ R : Subalgebra k K,
      Dominates (comapBase R₁') R → Dominates (comapBase (K := K) R'') R := by
    intro R₁' h1 R h2
    have h3 := CubeVariety.dominates_comapBase (K := K) h1
    rw [comapBase_comapBase] at h3
    exact dominates_trans h3 h2
  unfold pullToExtension
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R'' (algebraMap K' K'' '' {g | ∃ R₁' ∈ X', Dominates (comapBase R'') R₁' ∧
        g ∈ spanIn R₁' (algebraMap K K' '' {f | ∃ R ∈ X₀, Dominates (comapBase R₁') R ∧ f ∈ J R})}) := hx
    refine (Submodule.span_le.2 ?_) hx'
    rintro _ ⟨g, ⟨R₁', -, hd₁, hg⟩, rfl⟩
    have h := CubeExtension.algebraMap_mem_spanIn_image (R' := R'') (fun a ha => hd₁.1 ha) hg
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨f, ⟨R, hR, hdR, hf⟩, rfl⟩, rfl⟩
    exact ⟨f, ⟨R, hR, hdd R₁' hd₁ R hdR, hf⟩, IsScalarTower.algebraMap_apply K K' K'' f⟩
  · intro x hx
    have hx' : x ∈ Submodule.span R'' (algebraMap K K'' '' {f | ∃ R ∈ X₀, Dominates (comapBase R'') R ∧ f ∈ J R}) := hx
    refine (Submodule.span_le.2 ?_) hx'
    rintro _ ⟨f, ⟨R, hR, hdR, hf⟩, rfl⟩
    obtain ⟨R₁, hR₁, hd₁⟩ := hlies R' hR'
    have hd2 := hdd R' hd' R₁ hd₁
    have heq := hV.dom_eq hX₀ hR hR₁ (CubeExtension.isLocalSubalgebra_comapBase hloc) hdR hd2
    subst heq
    refine Submodule.subset_span ⟨algebraMap K K' f, ⟨R', hR', hd', Submodule.subset_span ⟨f, ⟨R, hR, hd₁, hf⟩, rfl⟩⟩, ?_⟩
    exact (IsScalarTower.algebraMap_apply K K' K'' f).symm

theorem idealNormPullToExtension (k : Type u) [CommRing k] : IdealNormPullToExtension k := by
  intro K K' _ _ _ _ _ _ _ X₀ X' J w' w hX₀ hJ hlies hex hres
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (K := K)
  obtain ⟨R', hR', c'⟩ := hex
  obtain ⟨-, R, hR, hd⟩ := hlies R' hR'
  have c := ToricExtensionTube.isCentredAt_of_dominates hd hres c'
  obtain ⟨g, hg, S, -, hb, e⟩ := ValuativePointProperties.exists_max_toFun_eq_idealNorm hX₀ hJ hR c
  rw [e]
  unfold idealNorm
  refine IsGreatest.csSup_eq ⟨⟨R', hR', c', algebraMap K K' g,
    Submodule.subset_span ⟨g, ⟨R, hR, hd, hg⟩, rfl⟩, hres.2 g⟩, ?_⟩
  rintro _ ⟨R₂', hR₂', c₂', h, hh, rfl⟩
  have hset : ∀ y ∈ algebraMap K K' '' {f | ∃ R ∈ X₀, Dominates (comapBase R₂') R ∧ f ∈ J R},
      y ∈ R₂' ∧ w'.v y ≤ w.v g := by
    rintro _ ⟨f, ⟨R₃, hR₃, hd₃, hf⟩, rfl⟩
    have c₃ := ToricExtensionTube.isCentredAt_of_dominates hd₃ hres c₂'
    obtain rfl := eq_of_isCentredAt hX₀ hR₃ hR c₃ c
    refine ⟨hd₃.1 (hb f hf).1, ?_⟩
    rw [← hres.2 f]; exact (hb f hf).2
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toFun_le_of_mem_span c₂' (fun y hy => (hset y hy).1) (w.nonneg g) (fun y hy => (hset y hy).2) h hh).2

theorem idealNormPow (k : Type u) [CommRing k] : IdealNormPow k := by
  intro K _ _ _ W J w c hW hJ hc
  by_cases h : ∃ R ∈ W, w.IsCentredAt R
  · obtain ⟨R, hR, cR⟩ := h
    obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := ValuativePointProperties.exists_finite_generators hW hJ hR
    obtain ⟨g, hg, hb⟩ := ValuativePointProperties.exists_mem_forall_toFun_le_of_finite cR hS ⟨f0, hf0⟩ hSR
    have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
    have e1 := ValuativePointProperties.idealNorm_eq_toFun_of_forall_le hW hR cR hgJ (fun f hf => (hb f (hJS ▸ hf)).2)
    have hspan : Submodule.span R (J R) = Submodule.span R S := by
      rw [hJS]; exact Submodule.span_eq _
    have hpow : ∀ n : ℕ, ∀ x ∈ S ^ n, x ∈ R ∧ w.v x ≤ w.v g ^ n := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [pow_zero, Set.mem_one] at hx
        subst hx
        exact ⟨R.one_mem, by rw [w.one, pow_zero]⟩
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.1 hx
        obtain ⟨hyR, hyv⟩ := ih y hy
        have hzR := hSR hz
        refine ⟨R.mul_mem hyR hzR, ?_⟩
        rw [w.mul y (cR.1 hyR) z (cR.1 hzR), pow_succ]
        exact mul_le_mul hyv (hb z (Submodule.subset_span hz)).2 (w.nonneg z) (pow_nonneg (w.nonneg g) n)
    have hgpow : ∀ n : ℕ, w.v (g ^ n) = w.v g ^ n := by
      intro n
      induction n with
      | zero => simp [w.one]
      | succ n ih =>
        rw [pow_succ, w.mul _ (cR.1 (R.pow_mem (hSR hg) n)) _ (cR.1 (hSR hg)), ih, pow_succ]
    have hmem : g ^ c ∈ idealPow J c R := by
      show g ^ c ∈ ((Submodule.span R (J R)) ^ c : Submodule R K)
      exact Submodule.pow_mem_pow _ (Submodule.subset_span hgJ) c
    have hbd : ∀ f ∈ idealPow J c R, w.v f ≤ w.v (g ^ c) := by
      intro f hf
      have hf' : f ∈ ((Submodule.span R (J R)) ^ c : Submodule R K) := hf
      rw [hspan, Submodule.span_pow] at hf'
      rw [hgpow]
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toFun_le_of_mem_span cR (fun x hx => (hpow c x hx).1) (pow_nonneg (w.nonneg g) c)
        (fun x hx => (hpow c x hx).2) f hf').2
    rw [e1, ValuativePointProperties.idealNorm_eq_toFun_of_forall_le hW hR cR hmem hbd, hgpow]
  · have h0 : ∀ J' : IdealSheaf k K, idealNorm W J' w = 0 := by
      intro J'
      unfold idealNorm
      have hempty : {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J' R, t = w.v f} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, cR, -⟩
        exact h ⟨R, hR, cR⟩
      rw [hempty, Real.sSup_empty]
    rw [h0, h0, zero_pow hc.ne']

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
