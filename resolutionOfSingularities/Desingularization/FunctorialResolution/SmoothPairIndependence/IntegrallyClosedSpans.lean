import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.DescendedIdeals
import Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing.CommonCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.FormalTubes TensorProduct
open scoped nonZeroDivisors

noncomputable section

section

private theorem mem_integralClosureOfIdeal_iff' {P : Type*} [CommRing P] (I : Ideal P) (f : P) :
    f ∈ integralClosureOfIdeal I ↔ ∃ n : ℕ, ∃ c : ℕ → P, 0 < n ∧ (∀ i, c i ∈ I ^ i) ∧
      f ^ n + ∑ i ∈ Finset.range n, c (n - i) * f ^ i = 0 := Iff.rfl

theorem mem_integralClosureIdeal_of_mem {R : Type*} [CommRing R] (I : Ideal R) {f : R} (hf : f ∈ I) : f ∈ integralClosureOfIdeal I := by
  rw [mem_integralClosureOfIdeal_iff']
  refine ⟨1, fun i => if i = 1 then -f else 0, Nat.one_pos, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      rw [pow_one]
      exact I.neg_mem hf
    · exact Ideal.zero_mem _
  · simp

theorem span_integrallyClosed_map_ringEquiv {T R : Type*} [CommRing T] [CommRing R] (e : T ≃+* R) (I : Ideal T)
    (h : integralClosureOfIdeal I = (I : Set T)) :
    integralClosureOfIdeal (I.map (e : T →+* R)) = ((I.map (e : T →+* R) : Ideal R) : Set R) := by
  ext x
  constructor
  · intro hx
    have h1 := Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing.mem_integralClosureIdeal_symm e I hx
    rw [h] at h1
    have h2 : (e : T →+* R) (e.symm x) ∈ I.map (e : T →+* R) := Ideal.mem_map_of_mem _ h1
    simpa using h2
  · intro hx
    exact mem_integralClosureIdeal_of_mem _ hx

end

section

private theorem pow_mul_mem_add_aux {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    (C : Subalgebra B KB) (J : Ideal C) (uC : C) {a b : KB} {j : ℕ}
    (ha : ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * a)
    (hb : ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * b) :
    ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * (a + b) := by
  obtain ⟨N₁, a', ha', hae⟩ := ha
  obtain ⟨N₂, b', hb', hbe⟩ := hb
  refine ⟨N₁ + N₂, uC ^ N₂ * a' + uC ^ N₁ * b',
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha') (Ideal.mul_mem_left _ _ hb'), ?_⟩
  push_cast
  rw [hae, hbe]
  ring

private theorem pow_mul_mem_mul_left_aux {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    (C : Subalgebra B KB) (J : Ideal C) (uC : C) {d c : KB} {j : ℕ}
    (hd : ∃ N : ℕ, (uC : KB) ^ N * d ∈ C)
    (hc : ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * c) :
    ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * (d * c) := by
  obtain ⟨N₁, hN₁⟩ := hd
  obtain ⟨N, c', hc', hce⟩ := hc
  obtain ⟨dC, hdC⟩ : ∃ dC : C, (dC : KB) = (uC : KB) ^ N₁ * d := ⟨⟨_, hN₁⟩, rfl⟩
  refine ⟨N₁ + N, dC * c', Ideal.mul_mem_left _ _ hc', ?_⟩
  push_cast
  rw [hdC, hce]
  ring

private theorem pow_mul_mem_mul_aux {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    (C : Subalgebra B KB) (J : Ideal C) (uC : C) {a b : KB} {j k : ℕ}
    (ha : ∃ N : ℕ, ∃ c' ∈ J ^ j, (c' : KB) = (uC : KB) ^ N * a)
    (hb : ∃ N : ℕ, ∃ c' ∈ J ^ k, (c' : KB) = (uC : KB) ^ N * b) :
    ∃ N : ℕ, ∃ c' ∈ J ^ (j + k), (c' : KB) = (uC : KB) ^ N * (a * b) := by
  obtain ⟨N₁, a', ha', hae⟩ := ha
  obtain ⟨N₂, b', hb', hbe⟩ := hb
  refine ⟨N₁ + N₂, a' * b', by rw [pow_add]; exact Ideal.mul_mem_mul ha' hb', ?_⟩
  push_cast
  rw [hae, hbe]
  ring

theorem span_integrallyClosed_of_localization {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] (C D : Subalgebra B KB) (hCD : C ≤ D)
    {u w : KB} (hu : u ∈ C) (hw : w ∈ D) (huw : u * w = 1) (hloc : ∀ d ∈ D, ∃ N : ℕ, u ^ N * d ∈ C)
    (S : Set KB) (hS : S ⊆ C)
    (hC : integralClosureOfIdeal (Ideal.span {z : C | (z : KB) ∈ S}) = (Ideal.span {z : C | (z : KB) ∈ S} : Set C)) :
    integralClosureOfIdeal (Ideal.span {z : D | (z : KB) ∈ S}) = (Ideal.span {z : D | (z : KB) ∈ S} : Set D) := by
  obtain ⟨uC, rfl⟩ : ∃ uC : C, (uC : KB) = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨wD, rfl⟩ : ∃ wD : D, (wD : KB) = w := ⟨⟨w, hw⟩, rfl⟩
  have hgen : ∀ c ∈ Ideal.span {z : D | (z : KB) ∈ S},
      ∃ N : ℕ, ∃ c' ∈ Ideal.span {z : C | (z : KB) ∈ S} ^ 1, (c' : KB) = (uC : KB) ^ N * (c : KB) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem z hz =>
      refine ⟨0, ⟨z, hS (show (z : KB) ∈ S from hz)⟩, ?_, by simp⟩
      rw [pow_one]
      exact Ideal.subset_span (by exact hz)
    | zero => exact ⟨0, 0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add]
      exact pow_mul_mem_add_aux C _ uC hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul]
      exact pow_mul_mem_mul_left_aux C _ uC (hloc a a.2) hx
  have hpow : ∀ j : ℕ, ∀ c ∈ Ideal.span {z : D | (z : KB) ∈ S} ^ j,
      ∃ N : ℕ, ∃ c' ∈ Ideal.span {z : C | (z : KB) ∈ S} ^ j, (c' : KB) = (uC : KB) ^ N * (c : KB) := by
    intro j
    induction j with
    | zero =>
      intro c _
      obtain ⟨N, hN⟩ := hloc c c.2
      exact ⟨N, ⟨_, hN⟩, by simp, rfl⟩
    | succ j ih =>
      intro c hc
      rw [pow_succ] at hc
      refine Submodule.mul_induction_on hc ?_ ?_
      · intro m hm n hn
        rw [Subalgebra.coe_mul]
        exact pow_mul_mem_mul_aux C _ uC (ih m hm) (hgen n hn)
      · intro x y hx hy
        rw [Subalgebra.coe_add]
        exact pow_mul_mem_add_aux C _ uC hx hy
  have hincl : ∀ z ∈ Ideal.span {z : C | (z : KB) ∈ S},
      Subalgebra.inclusion hCD z ∈ Ideal.span {z : D | (z : KB) ∈ S} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact Ideal.subset_span (by exact hz)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Ideal.add_mem _ ha hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hb
  ext x
  constructor
  · intro hx
    obtain ⟨n, c, hn, hc, hsum⟩ := (mem_integralClosureOfIdeal_iff' _ _).1 hx
    obtain ⟨Nx, hNx⟩ := hloc x x.2
    choose Nf c' hc' hce using fun i => hpow i (c i) (hc i)
    obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, Nx ≤ M ∧ ∀ i, i ≤ n → Nf i ≤ M :=
      ⟨Nx + ∑ i ∈ Finset.range (n + 1), Nf i, Nat.le_add_right _ _, fun i hi =>
        Nat.le_trans (Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) (Nat.le_add_left _ _)⟩
    obtain ⟨xC, hxC⟩ : ∃ xC : C, (xC : KB) = (uC : KB) ^ Nx * x := ⟨⟨_, hNx⟩, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : C, (y : KB) = (uC : KB) ^ M * x := by
      refine ⟨uC ^ (M - Nx) * xC, ?_⟩
      push_cast
      rw [hxC, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hM1]
    let d : ℕ → C := fun i => uC ^ (M * i - Nf i) * c' i
    have hd : ∀ i, 1 ≤ i → i ≤ n → (d i : KB) = (uC : KB) ^ (M * i) * c i := by
      intro i h1 h2
      have hle : Nf i ≤ M * i := (hM2 i h2).trans (Nat.le_mul_of_pos_right M h1)
      show ((uC ^ (M * i - Nf i) * c' i : C) : KB) = _
      push_cast
      rw [hce, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    have hsumK : (x : KB) ^ n + ∑ i ∈ Finset.range n, (c (n - i) : KB) * (x : KB) ^ i = 0 := by
      have h0 := congrArg (fun z : D => (z : KB)) hsum
      push_cast at h0
      exact h0
    have hyI : y ∈ integralClosureOfIdeal (Ideal.span {z : C | (z : KB) ∈ S}) := by
      rw [mem_integralClosureOfIdeal_iff']
      refine ⟨n, d, hn, fun i => Ideal.mul_mem_left _ _ (hc' i), ?_⟩
      apply Subtype.val_injective
      have e1 : ((y ^ n + ∑ i ∈ Finset.range n, d (n - i) * y ^ i : C) : KB) =
          (uC : KB) ^ (M * n) * ((x : KB) ^ n + ∑ i ∈ Finset.range n, (c (n - i) : KB) * (x : KB) ^ i) := by
        push_cast
        rw [mul_add, Finset.mul_sum, hy, mul_pow, ← pow_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.1 hi
        rw [hd (n - i) (by omega) (by omega), mul_pow, ← pow_mul]
        have e : M * n = M * (n - i) + M * i := by rw [← Nat.mul_add, Nat.sub_add_cancel hi'.le]
        rw [e, pow_add]
        ring
      rw [e1, hsumK, mul_zero]
      simp
    rw [hC] at hyI
    have hxeq : x = wD ^ M * Subalgebra.inclusion hCD y := by
      apply Subtype.val_injective
      push_cast
      rw [Subalgebra.coe_inclusion, hy, ← mul_assoc, ← mul_pow, mul_comm (wD : KB), huw, one_pow, one_mul]
    rw [SetLike.mem_coe, hxeq]
    exact Ideal.mul_mem_left _ _ (hincl y hyI)
  · intro hx
    exact mem_integralClosureIdeal_of_mem _ hx

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K] [IsLocalization (nonZeroDivisors B) KB]

theorem span_integrallyClosed_smooth_base_change [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X')) :
    integralClosureOfIdeal (Ideal.span {z : Algebra.adjoin B (φ '' (X' : Set K)) | (z : KB) ∈ φ '' JG}) =
      (Ideal.span {z : Algebra.adjoin B (φ '' (X' : Set K)) | (z : KB) ∈ φ '' JG} : Set _) := by
  classical
  letI : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B KB := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsNoetherianRing X' := hN
  let φA : K →ₐ[A] KB := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let βA : B →ₐ[A] KB := IsScalarTower.toAlgHom A B KB
  let ψK : B ⊗[A] K →ₐ[A] KB := Algebra.TensorProduct.productMap βA φA
  let i1 : ↥X' ⊗[A] B →ₐ[A] K ⊗[A] B := Algebra.TensorProduct.map X'.val (AlgHom.id A B)
  let ψ : ↥X' ⊗[A] B →ₐ[A] KB := ψK.comp ((Algebra.TensorProduct.comm A K B).toAlgHom.comp i1)
  have hψ : ∀ (x : X') (b : B), ψ (x ⊗ₜ b) = algebraMap B KB b * φ x := by
    intro x b
    simp [ψ, ψK, i1, βA, φA, Algebra.TensorProduct.productMap_apply_tmul]
  have hinjK : Function.Injective ψK.toRingHom :=
    injective_tensor_localization (algebraMap B KB) (IsLocalization.injective (M := nonZeroDivisors B) KB le_rfl)
      ψK.toRingHom (fun b => by simp [ψK, βA, Algebra.TensorProduct.productMap_apply_tmul])
  have hinj1 : Function.Injective i1 := by
    have h := Module.Flat.rTensor_preserves_injective_linearMap (M := B) X'.val.toLinearMap
      (by exact Subtype.val_injective)
    have hfun : (i1 : ↥X' ⊗[A] B → K ⊗[A] B) = LinearMap.rTensor B X'.val.toLinearMap := by
      funext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x b => simp [i1]
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    rw [hfun]
    exact h
  have hinj : Function.Injective ψ := by
    intro s t hst
    apply hinj1
    apply (Algebra.TensorProduct.comm A K B).injective
    exact hinjK (show ψK.toRingHom ((Algebra.TensorProduct.comm A K B) (i1 s)) =
      ψK.toRingHom ((Algebra.TensorProduct.comm A K B) (i1 t)) from hst)
  have hmem : ∀ t, ψ t ∈ Algebra.adjoin B (φ '' (X' : Set K)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | tmul x b =>
      rw [hψ]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin ⟨x, x.2, rfl⟩)
    | add s t hs ht => rw [map_add]; exact Subalgebra.add_mem _ hs ht
  have hsurj : ∀ z ∈ Algebra.adjoin B (φ '' (X' : Set K)), ∃ t, ψ t = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      exact ⟨(⟨j, hj⟩ : X') ⊗ₜ (1 : B), by rw [hψ]; simp⟩
    | algebraMap r => exact ⟨(1 : X') ⊗ₜ r, by rw [hψ]; simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s + t, map_add _ _ _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨t, rfl⟩ := hb
      exact ⟨s * t, map_mul _ _ _⟩
  let g : (↥X' ⊗[A] B) →+* Algebra.adjoin B (φ '' (X' : Set K)) :=
    ψ.toRingHom.codRestrict _ (fun t => hmem t)
  have hbij : Function.Bijective g := by
    refine ⟨fun s t hst => hinj (congrArg Subtype.val hst), fun z => ?_⟩
    obtain ⟨t, ht⟩ := hsurj z z.2
    exact ⟨t, Subtype.ext ht⟩
  let e := RingEquiv.ofBijective g hbij
  have he : ∀ t, (e t : KB) = ψ t := fun _ => rfl
  have hea : ∀ f : X', ((e (algebraMap X' (↥X' ⊗[A] B) f) : Algebra.adjoin B (φ '' (X' : Set K))) : KB) = φ f := by
    intro f
    rw [he, Algebra.TensorProduct.algebraMap_apply, hψ]
    simp
  have hI := Desingularization.FunctorialResolution.integral_closure_ideal_smooth_base_change ↥X' (↥X' ⊗[A] B)
    (Ideal.span {f : X' | (f : K) ∈ JG})
  have hsetI : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {f : X' | (f : K) ∈ JG}) =
      (Ideal.span {f : X' | (f : K) ∈ JG} : Set X') := by
    ext y
    rw [← Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.mem_integralClosureIdeal_iff, hJ]
  have hB' : integralClosureOfIdeal ((Ideal.span {f : X' | (f : K) ∈ JG}).map (algebraMap X' (↥X' ⊗[A] B))) =
      ((Ideal.span {f : X' | (f : K) ∈ JG}).map (algebraMap X' (↥X' ⊗[A] B)) : Set (↥X' ⊗[A] B)) := by
    ext y
    rw [Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.mem_integralClosureIdeal_iff]
    have h2 := Set.ext_iff.1 hI y
    rw [hsetI] at h2
    exact h2.symm
  have hspan : ((Ideal.span {f : X' | (f : K) ∈ JG}).map (algebraMap X' (↥X' ⊗[A] B))).map
      (e : ↥X' ⊗[A] B →+* Algebra.adjoin B (φ '' (X' : Set K))) =
      Ideal.span {z : Algebra.adjoin B (φ '' (X' : Set K)) | (z : KB) ∈ φ '' JG} := by
    rw [Ideal.map_map, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f, hf, ?_⟩
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
      rw [hea]
    · rintro ⟨j, hj, hjz⟩
      refine ⟨⟨j, hJG hj⟩, hj, ?_⟩
      apply Subtype.ext
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
      rw [hea]
      exact hjz
  have key := span_integrallyClosed_map_ringEquiv e _ hB'
  rw [hspan] at key
  exact key

theorem span_integrallyClosed_pullback_of_localization [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X'))
    (D : Subalgebra B KB) (hCD : Algebra.adjoin B (φ '' (X' : Set K)) ≤ D) {u w : KB}
    (hu : u ∈ Algebra.adjoin B (φ '' (X' : Set K))) (hw : w ∈ D) (huw : u * w = 1)
    (hloc : ∀ d ∈ D, ∃ N : ℕ, u ^ N * d ∈ Algebra.adjoin B (φ '' (X' : Set K))) :
    integralClosureOfIdeal (Ideal.span {z : D | (z : KB) ∈ φ '' JG}) = (Ideal.span {z : D | (z : KB) ∈ φ '' JG} : Set D) := by
  exact span_integrallyClosed_of_localization _ D hCD hu hw huw hloc (φ '' JG)
    (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := hz
      exact Algebra.subset_adjoin ⟨j, hJG hj, rfl⟩)
    (span_integrallyClosed_smooth_base_change φ hφ X' hN JG hJG hJ)

theorem span_integrallyClosed_pullback_of_adjoin_inverse [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X'))
    (D : Subalgebra B KB) {u w : KB} (hu : u ∈ Algebra.adjoin B (φ '' (X' : Set K))) (huw : u * w = 1)
    (hD : D = Algebra.adjoin B ((Algebra.adjoin B (φ '' (X' : Set K)) : Set KB) ∪ {w})) :
    integralClosureOfIdeal (Ideal.span {z : D | (z : KB) ∈ φ '' JG}) = (Ideal.span {z : D | (z : KB) ∈ φ '' JG} : Set D) := by
  subst hD
  exact span_integrallyClosed_pullback_of_localization φ hφ X' hN JG hJG hJ _
    (fun z hz => Algebra.subset_adjoin (Or.inl hz)) hu (Algebra.subset_adjoin (Or.inr rfl)) huw
    (fun d hd => exists_pow_mul_mem_of_mem_adjoin_inv _ hu huw d hd)

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
