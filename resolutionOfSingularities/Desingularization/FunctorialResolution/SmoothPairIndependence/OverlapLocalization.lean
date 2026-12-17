import Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapNormality
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
import Desingularization.FunctorialResolution.ChainConstruction.FiniteIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution
open scoped nonZeroDivisors

noncomputable section

section

variable {B L : Type u} [CommRing B] [CommRing L] [Algebra B L]

theorem mul_mem_of_mem_span_of_le (O D : Subalgebra B L) (hO : O ≤ D) {N : Set L} {ig : L}
    (hN : ∀ n ∈ N, n * ig ∈ D) {x : L} (hx : x ∈ Submodule.span O N) : x * ig ∈ D := by
  induction hx using Submodule.span_induction with
  | mem n hn => exact hN n hn
  | zero => rw [zero_mul]; exact D.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact D.add_mem hx hy
  | smul o x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact D.mul_mem (hO o.2) hx

theorem mul_mem_of_mem_span_base (D : Subalgebra B L) {N : Set L} {ig : L}
    (hN : ∀ n ∈ N, n * ig ∈ D) {x : L} (hx : x ∈ Submodule.span B N) : x * ig ∈ D := by
  induction hx using Submodule.span_induction with
  | mem n hn => exact hN n hn
  | zero => rw [zero_mul]; exact D.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact D.add_mem hx hy
  | smul b x _ hx => rw [Algebra.smul_def, mul_assoc]; exact D.mul_mem (D.algebraMap_mem b) hx

theorem cross_inverse_mem_of_span_eq (E₁ E₂ : Subalgebra B L) {H₁ H₂ : Set L} {h₁ h₂ ih₁ ih₂ : L}
    (hspan : Submodule.span B H₁ = Submodule.span B H₂)
    (hh₁ : h₁ ∈ H₁) (hh₂ : h₂ ∈ H₂) (e₁ : h₁ * ih₁ = 1) (e₂ : h₂ * ih₂ = 1)
    (hE₁ : ∀ y ∈ E₁, IsIntegral (Algebra.adjoin B ((fun n => n * ih₁) '' H₁)) y)
    (hG₁ : ∀ n ∈ H₁, n * ih₁ ∈ E₁) (hG₂ : ∀ n ∈ H₂, n * ih₂ ∈ E₂)
    (hcl₂ : ∀ y, IsIntegral E₂ y → y ∈ E₂) :
    h₁ * ih₂ ∈ E₂ ∧ h₂ * ih₁ ∈ E₁ ∧ (h₁ * ih₂) * (h₂ * ih₁) = 1 ∧
      E₁ ≤ Algebra.adjoin B ((E₂ : Set L) ∪ {h₂ * ih₁}) := by
  have k₂ : ∀ n ∈ H₁, n * ih₂ ∈ E₂ := fun n hn =>
    mul_mem_of_mem_span_base E₂ hG₂ (by rw [← hspan]; exact Submodule.subset_span hn)
  have k₁ : ∀ n ∈ H₂, n * ih₁ ∈ E₁ := fun n hn =>
    mul_mem_of_mem_span_base E₁ hG₁ (by rw [hspan]; exact Submodule.subset_span hn)
  have hprod : (h₁ * ih₂) * (h₂ * ih₁) = 1 := by
    calc (h₁ * ih₂) * (h₂ * ih₁) = (h₁ * ih₁) * (h₂ * ih₂) := by ring
      _ = 1 := by rw [e₁, e₂, one_mul]
  refine ⟨k₂ h₁ hh₁, k₁ h₂ hh₂, hprod, ?_⟩
  intro y hy
  have hsub : ∀ x ∈ Algebra.adjoin B ((fun n => n * ih₁) '' H₁),
      x ∈ Algebra.adjoin B ((E₂ : Set L) ∪ {h₂ * ih₁}) := by
    intro x hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨n, hn, rfl⟩
    have hn' : n * ih₁ = (n * ih₂) * (h₂ * ih₁) := by
      calc n * ih₁ = n * ih₁ * (h₂ * ih₂) := by rw [e₂, mul_one]
        _ = (n * ih₂) * (h₂ * ih₁) := by ring
    show n * ih₁ ∈ _
    rw [hn']
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (k₂ n hn)))
      (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
  exact mem_adjoin_inv_of_isIntegral E₂ hcl₂ (k₂ h₁ hh₁) hprod y
    (isIntegral_of_subset _ _ hsub (hE₁ y hy))

theorem exists_inverse_adjoin_union_eq_of_span_eq (S₁ S₂ N₁ N₂ : Set L) (C₁ C₂ : Subalgebra B L) {u₀ w₀ g₁ g₂ ig₁ ig₂ : L}
    (hu₀ : u₀ ∈ Algebra.adjoin B S₂) (hw₀ : w₀ ∈ Algebra.adjoin B S₁) (e₀ : u₀ * w₀ = 1)
    (hE : Algebra.adjoin B S₁ ≤ Algebra.adjoin B ((Algebra.adjoin B S₂ : Set L) ∪ {w₀}))
    (hS₁ : S₁ ⊆ C₁) (hS₂ : S₂ ⊆ C₂)
    (hg₁ : g₁ ∈ N₁) (hg₂ : g₂ ∈ N₂) (e₁ : g₁ * ig₁ = 1) (e₂ : g₂ * ig₂ = 1)
    (hG₁ : ∀ n ∈ N₁, n * ig₁ ∈ C₁) (hG₂ : ∀ n ∈ N₂, n * ig₂ ∈ C₂)
    (hC₁ : ∀ y ∈ C₁, IsIntegral (Algebra.adjoin B (S₁ ∪ (fun n => n * ig₁) '' N₁)) y)
    (hcl₂ : ∀ y, IsIntegral C₂ y → y ∈ C₂)
    (hnn : Submodule.span (Algebra.adjoin B (S₁ ∪ S₂)) N₁ = Submodule.span (Algebra.adjoin B (S₁ ∪ S₂)) N₂) :
    ∃ u ∈ C₂, ∃ w ∈ Algebra.adjoin B ((C₁ : Set L) ∪ C₂), u * w = 1 ∧
      Algebra.adjoin B ((C₁ : Set L) ∪ C₂) = Algebra.adjoin B ((C₂ : Set L) ∪ {w}) := by
  have hS₂C₂ : Algebra.adjoin B S₂ ≤ C₂ := Algebra.adjoin_le hS₂
  have hS₁C₁ : Algebra.adjoin B S₁ ≤ C₁ := Algebra.adjoin_le hS₁
  have hu₀C : u₀ ∈ C₂ := hS₂C₂ hu₀
  have hT₀ : Algebra.adjoin B S₁ ≤ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀}) :=
    hE.trans (Algebra.adjoin_mono (Set.union_subset_union_left _ hS₂C₂))
  have hOT₀ : Algebra.adjoin B (S₁ ∪ S₂) ≤ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀}) := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun x hx => hT₀ (Algebra.subset_adjoin hx)
    · exact fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (hS₂ hx))
  have hg₁N₂ : g₁ ∈ Submodule.span (Algebra.adjoin B (S₁ ∪ S₂)) N₂ := by
    rw [← hnn]; exact Submodule.subset_span hg₁
  have hg₂N₁ : g₂ ∈ Submodule.span (Algebra.adjoin B (S₁ ∪ S₂)) N₁ := by
    rw [hnn]; exact Submodule.subset_span hg₂
  have h12 : g₁ * ig₂ ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀}) :=
    mul_mem_of_mem_span_of_le _ _ hOT₀
      (fun n hn => Algebra.subset_adjoin (Set.mem_union_left _ (hG₂ n hn))) hg₁N₂
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoin_inv C₂ hu₀C e₀ _ h12
  have huw : u₀ * (u₀ ^ N * (g₁ * ig₂)) * (w₀ ^ (N + 1) * (g₂ * ig₁)) = 1 := by
    calc u₀ * (u₀ ^ N * (g₁ * ig₂)) * (w₀ ^ (N + 1) * (g₂ * ig₁))
        = (u₀ * w₀) ^ (N + 1) * (g₁ * ig₁) * (g₂ * ig₂) := by ring
      _ = 1 := by rw [e₀, e₁, e₂]; simp
  have hw₀eq : w₀ = u₀ ^ N * (g₁ * ig₂) * (w₀ ^ (N + 1) * (g₂ * ig₁)) := by
    calc w₀ = (u₀ * w₀) ^ N * w₀ * (g₁ * ig₁) * (g₂ * ig₂) := by rw [e₀, e₁, e₂]; simp
      _ = _ := by ring
  have hgw : g₂ * ig₁ = u₀ ^ (N + 1) * (w₀ ^ (N + 1) * (g₂ * ig₁)) := by
    calc g₂ * ig₁ = (u₀ * w₀) ^ (N + 1) * (g₂ * ig₁) := by rw [e₀]; simp
      _ = _ := by ring
  have hOD : Algebra.adjoin B (S₁ ∪ S₂) ≤ Algebra.adjoin B ((C₁ : Set L) ∪ C₂) :=
    Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (hS₁ hx)))
      (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ (hS₂ hx))))
  have hw₀D : w₀ ∈ Algebra.adjoin B ((C₁ : Set L) ∪ C₂) :=
    Algebra.subset_adjoin (Set.mem_union_left _ (hS₁C₁ hw₀))
  have hgD : g₂ * ig₁ ∈ Algebra.adjoin B ((C₁ : Set L) ∪ C₂) :=
    mul_mem_of_mem_span_of_le _ _ hOD
      (fun n hn => Algebra.subset_adjoin (Set.mem_union_left _ (hG₁ n hn))) hg₂N₁
  have hwD : w₀ ^ (N + 1) * (g₂ * ig₁) ∈ Algebra.adjoin B ((C₁ : Set L) ∪ C₂) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hw₀D _) hgD
  have huC : u₀ * (u₀ ^ N * (g₁ * ig₂)) ∈ C₂ := C₂.mul_mem hu₀C hN
  refine ⟨_, huC, _, hwD, huw, le_antisymm ?_ ?_⟩
  · have hTcl := mem_adjoin_inv_of_isIntegral C₂ hcl₂ huC huw
    have hw₀T : w₀ ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) := by
      have hm : u₀ ^ N * (g₁ * ig₂) * (w₀ ^ (N + 1) * (g₂ * ig₁)) ∈
          Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) :=
        Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ hN))
          (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
      convert hm using 1
    have hgT : g₂ * ig₁ ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) := by
      have hm : u₀ ^ (N + 1) * (w₀ ^ (N + 1) * (g₂ * ig₁)) ∈
          Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) :=
        Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ hu₀C)) _)
          (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
      convert hm using 1
    have hS₁T : ∀ x ∈ S₁, x ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) := by
      intro x hx
      have hle : Algebra.adjoin B ((Algebra.adjoin B S₂ : Set L) ∪ {w₀}) ≤
          Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) :=
        Algebra.adjoin_le (Set.union_subset
          (fun z hz => Algebra.subset_adjoin (Set.mem_union_left _ (hS₂C₂ hz)))
          (Set.singleton_subset_iff.2 hw₀T))
      exact hle (hE (Algebra.subset_adjoin hx))
    have hOT : Algebra.adjoin B (S₁ ∪ S₂) ≤ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) :=
      Algebra.adjoin_le (Set.union_subset hS₁T
        (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (hS₂ hx))))
    have hsub : ∀ x ∈ Algebra.adjoin B (S₁ ∪ (fun n => n * ig₁) '' N₁),
        x ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) := by
      intro x hx
      refine Algebra.adjoin_le (Set.union_subset hS₁T ?_) hx
      rintro _ ⟨n, hn, rfl⟩
      have hn2 : n * ig₂ ∈ Algebra.adjoin B ((C₂ : Set L) ∪ {w₀ ^ (N + 1) * (g₂ * ig₁)}) :=
        mul_mem_of_mem_span_of_le _ _ hOT
          (fun m hm => Algebra.subset_adjoin (Set.mem_union_left _ (hG₂ m hm)))
          (by rw [← hnn]; exact Submodule.subset_span hn)
      have hn' : n * ig₁ = n * ig₂ * (g₂ * ig₁) := by
        calc n * ig₁ = n * ig₁ * (g₂ * ig₂) := by rw [e₂, mul_one]
          _ = _ := by ring
      show n * ig₁ ∈ _
      rw [hn']
      exact Subalgebra.mul_mem _ hn2 hgT
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun y hy => hTcl y (isIntegral_of_subset _ _ hsub (hC₁ y hy))
    · exact fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  · exact Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ hx))
      (Set.singleton_subset_iff.2 hwD))

end

section

variable {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]

theorem adjoin_fg_of_finite_generating_subset (s t : Set L) (ht : t.Finite) (h1 : t ⊆ Algebra.adjoin R s) (h2 : s ⊆ Algebra.adjoin R t) :
    (Algebra.adjoin R s).FG := by
  have h : Algebra.adjoin R s = Algebra.adjoin R t :=
    le_antisymm (Algebra.adjoin_le h2) (Algebra.adjoin_le h1)
  rw [h]
  exact ⟨ht.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem adjoin_union_finite_fg (S : Subalgebra R L) (hS : S.FG) (T : Set L) (hT : T.Finite) :
    (Algebra.adjoin R ((S : Set L) ∪ T)).FG := by
  obtain ⟨s₀, hs₀⟩ := hS
  refine adjoin_fg_of_finite_generating_subset _ ((s₀ : Set L) ∪ T) (s₀.finite_toSet.union hT) ?_ ?_
  · refine Set.union_subset ?_ ?_
    · intro x hx
      exact Algebra.subset_adjoin (Set.mem_union_left _ (by rw [← hs₀]; exact Algebra.subset_adjoin hx))
    · intro x hx
      exact Algebra.subset_adjoin (Set.mem_union_right _ hx)
  · refine Set.union_subset ?_ ?_
    · intro x hx
      rw [← hs₀] at hx
      exact Algebra.adjoin_mono Set.subset_union_left hx
    · intro x hx
      exact Algebra.subset_adjoin (Set.mem_union_right _ hx)

end

section

variable {k A K B KB : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  [IsLocalization (nonZeroDivisors A) K] [CommRing B] [Algebra k B] [CommRing KB] [Algebra B KB]
  [IsLocalization (nonZeroDivisors B) KB]

theorem fg_and_isNoetherian_chart [PerfectField k] [Algebra.FiniteType k A] [IsReduced A] (C : ChartChain A K) (i : Fin C.numFirstCharts) :
    (C.firstChart i).FG ∧ IsNoetherianRing (C.firstChart i) := by
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hR : (Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (algebraMap A K (C.firstGenerator i))) ''
        Set.range (algebraMap A K ∘ C.firstGenerator))).FG := by
    refine adjoin_fg_of_finite_generating_subset _ _ ((Set.finite_range _).image _)
      (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ hx)) ?_
    refine Set.union_subset ?_ (fun x hx => Algebra.subset_adjoin hx)
    rintro _ ⟨x, rfl⟩
    exact Subalgebra.algebraMap_mem _ x
  have hfg : (C.firstChart i).FG := ChainConstruction.integralClosure_fg k A K ‹_› ‹_› _ hR
  refine ⟨hfg, ?_⟩
  haveI : Algebra.FiniteType A (C.firstChart i) := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FiniteType.isNoetherianRing A (C.firstChart i)

theorem smooth_pullback_chart_integral_generators [IsNoetherianRing A] [IsReduced A] [PerfectField k] [Algebra.FiniteType k B] [IsReduced B]
    (a : A →ₐ[k] B) (sm : (a : A →+* B).Smooth) (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp a) (C : ChartChain A K) (hcc : ∀ i, C.firstGenerator i ∈ A⁰)
    (i : Fin C.numFirstCharts) :
    (∀ y ∈ Algebra.adjoin B (φ '' (C.firstChart i : Set K)),
      IsIntegral (Algebra.adjoin B ((fun n => n * φ (Ring.inverse (algebraMap A K (C.firstGenerator i)))) ''
        Set.range (fun j => algebraMap B KB (a (C.firstGenerator j))))) y) ∧
    (∀ n ∈ Set.range (fun j => algebraMap B KB (a (C.firstGenerator j))),
      n * φ (Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ Algebra.adjoin B (φ '' (C.firstChart i : Set K))) ∧
    (∀ y, IsIntegral (Algebra.adjoin B (φ '' (C.firstChart i : Set K))) y → y ∈ Algebra.adjoin B (φ '' (C.firstChart i : Set K))) ∧
    algebraMap B KB (a (C.firstGenerator i)) * φ (Ring.inverse (algebraMap A K (C.firstGenerator i))) = 1 ∧
    (Algebra.adjoin B (φ '' (C.firstChart i : Set K))).FG := by
  letI : Algebra A B := (a : A →+* B).toAlgebra
  haveI : Algebra.Smooth A B := sm
  have hφ' : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) := hφ
  have hφι : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x) := fun x => RingHom.congr_fun hφ x
  have hunit : IsUnit (algebraMap A K (C.firstGenerator i)) := IsLocalization.map_units K ⟨_, hcc i⟩
  obtain ⟨hbc, hcl⟩ := adjoin_chain_baseChange φ hφ' C i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hbc, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hy
    refine isIntegral_of_subset _ _ ?_ hy
    intro x hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨x, rfl⟩ | ⟨n, ⟨j, rfl⟩, rfl⟩
    · rw [SetLike.mem_coe, hφι]; exact Subalgebra.algebraMap_mem _ _
    · refine Algebra.subset_adjoin ⟨algebraMap B KB (a (C.firstGenerator j)), ⟨j, rfl⟩, ?_⟩
      simp only [Function.comp_apply, map_mul, hφι]
  · rintro _ ⟨j, rfl⟩
    have hmem : algebraMap A K (C.firstGenerator j) * Ring.inverse (algebraMap A K (C.firstGenerator i)) ∈
        C.firstChart i :=
      adjoin_le_normalizedBlowup _ _ _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, ⟨j, rfl⟩, rfl⟩))
    have := Algebra.subset_adjoin (R := B) (Set.mem_image_of_mem φ hmem)
    simpa only [map_mul, hφι, SetLike.mem_coe] using this
  · exact hcl
  · rw [← hφι, ← map_mul, Ring.mul_inverse_cancel _ hunit, map_one]
  · rw [hbc]
    refine ChainConstruction.integralClosure_fg k B KB ‹_› ‹_› _ ?_
    refine adjoin_fg_of_finite_generating_subset _ (φ '' ((fun n => n * Ring.inverse (algebraMap A K (C.firstGenerator i))) ''
      Set.range (algebraMap A K ∘ C.firstGenerator))) (((Set.finite_range _).image _).image _) ?_ ?_
    · exact fun x hx => Algebra.subset_adjoin (Set.image_mono Set.subset_union_right hx)
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨x, rfl⟩ | hz
      · rw [SetLike.mem_coe, hφι]; exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin (Set.mem_image_of_mem φ hz)

theorem smooth_pullback_refinedChart_integral_generators [IsReduced A] [PerfectField k] [Algebra.FiniteType k B] [IsReduced B]
    (a : A →ₐ[k] B) (sm : (a : A →+* B).Smooth) (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp a) (C : ChartChain A K)
    (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (hN : IsNoetherianRing (C.firstChart i)) (hnz : C.secondGenerator i l ∈ K⁰)
    (hEfg : (Algebra.adjoin B (φ '' (C.firstChart i : Set K))).FG) :
    (∀ y ∈ Algebra.adjoin B (φ '' (C.secondChart i l : Set K)),
      IsIntegral (Algebra.adjoin B (φ '' (C.firstChart i : Set K) ∪
        (fun n => n * φ (Ring.inverse (C.secondGenerator i l))) '' (φ '' Set.range (C.secondGenerator i)))) y) ∧
    φ '' (C.firstChart i : Set K) ⊆ Algebra.adjoin B (φ '' (C.secondChart i l : Set K)) ∧
    (∀ n ∈ φ '' Set.range (C.secondGenerator i),
      n * φ (Ring.inverse (C.secondGenerator i l)) ∈ Algebra.adjoin B (φ '' (C.secondChart i l : Set K))) ∧
    (∀ y, IsIntegral (Algebra.adjoin B (φ '' (C.secondChart i l : Set K))) y →
      y ∈ Algebra.adjoin B (φ '' (C.secondChart i l : Set K))) ∧
    φ (C.secondGenerator i l) * φ (Ring.inverse (C.secondGenerator i l)) = 1 ∧
    (Algebra.adjoin B (φ '' (C.secondChart i l : Set K))).FG := by
  letI : Algebra A B := (a : A →+* B).toAlgebra
  haveI : Algebra.Smooth A B := sm
  have hφ' : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) := hφ
  obtain ⟨hbc, hcl⟩ := adjoin_secondChain_baseChange φ hφ' C i l hN
  have hunit : IsUnit (C.secondGenerator i l) := isUnit_of_mem_nonZeroDivisors_of_isLocalization (B := A) hnz
  have hsub2 : ∀ x ∈ (C.firstChart i : Set K) ∪
      (fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i),
      x ∈ C.secondChart i l :=
    fun x hx => adjoin_le_normalizedBlowup _ _ _ (Algebra.subset_adjoin hx)
  refine ⟨?_, ?_, ?_, hcl, ?_, ?_⟩
  · intro y hy
    rw [hbc, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hy
    refine isIntegral_of_subset _ _ ?_ hy
    intro x hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | ⟨n, hn, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_image_of_mem φ hz))
    · refine Algebra.subset_adjoin (Set.mem_union_right _ ⟨φ n, Set.mem_image_of_mem φ hn, ?_⟩)
      simp only [map_mul]
  · rintro _ ⟨x, hx, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_image_of_mem φ (hsub2 x (Set.mem_union_left _ hx)))
  · rintro _ ⟨n, hn, rfl⟩
    have := Algebra.subset_adjoin (R := B)
      (Set.mem_image_of_mem φ (hsub2 _ (Set.mem_union_right _ ⟨n, hn, rfl⟩)))
    simpa only [map_mul, SetLike.mem_coe] using this
  · rw [← map_mul, Ring.mul_inverse_cancel _ hunit, map_one]
  · rw [hbc]
    refine ChainConstruction.integralClosure_fg k B KB ‹_› ‹_› _ ?_
    rw [Set.image_union]
    have heq : Algebra.adjoin B (φ '' (C.firstChart i : Set K) ∪
        φ '' ((fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i))) =
        Algebra.adjoin B (((Algebra.adjoin B (φ '' (C.firstChart i : Set K))) : Set KB) ∪
          φ '' ((fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i))) := by
      refine le_antisymm (Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin))
        (Algebra.adjoin_le (Set.union_subset ?_ (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ hx))))
      exact fun x hx => Algebra.adjoin_mono Set.subset_union_left hx
    rw [heq]
    exact adjoin_union_finite_fg _ hEfg _ (((Set.finite_range _).image _).image _)

end

theorem overlap_is_localization (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] (𝔞 IS : Ideal A) (ea eb : ℕ)
    (C : ChartChain A (FractionRing A)) (hC : IsRegularChartChain 𝔞 (𝔞 ^ ea * IS ^ eb) IS C)
    (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (P : SmoothMapPair k A (FractionRing A) 𝔞 IS B (FractionRing B))
    (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i'))
    (hnn : Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪
          P.φ₂ '' (C.firstChart i' : Set (FractionRing A)))) (P.φ₁ '' Set.range (C.secondGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪
          P.φ₂ '' (C.firstChart i' : Set (FractionRing A)))) (P.φ₂ '' Set.range (C.secondGenerator i'))) :
    let Dv := Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪
      P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))
    let C₁ := Algebra.adjoin B (P.φ₁ '' (C.secondChart i l : Set (FractionRing A)))
    let C₂ := Algebra.adjoin B (P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))
    (∀ z : FractionRing B, IsIntegral Dv z → z ∈ Dv) ∧ IsNoetherianRing Dv ∧
      (letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra; Algebra.FiniteType k Dv) ∧
      IsIntegrallyClosed Dv ∧
      (∃ u ∈ C₁, ∃ w ∈ Dv, u * w = 1 ∧ Dv = Algebra.adjoin B ((C₁ : Set (FractionRing B)) ∪ {w})) ∧
      (∃ u ∈ C₂, ∃ w ∈ Dv, u * w = 1 ∧ Dv = Algebra.adjoin B ((C₂ : Set (FractionRing B)) ∪ {w})) ∧
      (∀ z : FractionRing B, IsIntegral C₁ z → z ∈ C₁) ∧ (∀ z : FractionRing B, IsIntegral C₂ z → z ∈ C₂) ∧
      Dv.FG ∧ C₁.FG ∧ C₂.FG := by
  intro Dv C₁ C₂
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨h0, hcc, hsg, -⟩ := hC
  have N1 := fg_and_isNoetherian_chart (k := k) C i
  have N2 := fg_and_isNoetherian_chart (k := k) C i'
  have F1 := smooth_pullback_chart_integral_generators P.a₁ P.smooth₁ P.φ₁ P.comp_algebraMap₁ C hcc i
  have F2 := smooth_pullback_chart_integral_generators P.a₂ P.smooth₂ P.φ₂ P.comp_algebraMap₂ C hcc i'
  have R1 := smooth_pullback_refinedChart_integral_generators P.a₁ P.smooth₁ P.φ₁ P.comp_algebraMap₁ C i l
    N1.2 (hsg i l).2 F1.2.2.2.2
  have R2 := smooth_pullback_refinedChart_integral_generators P.a₂ P.smooth₂ P.φ₂ P.comp_algebraMap₂ C i' l'
    N2.2 (hsg i' l').2 F2.2.2.2.2
  have hIdeal : Ideal.span (Set.range (fun j => P.a₁ (C.firstGenerator j))) =
      Ideal.span (Set.range (fun j => P.a₂ (C.firstGenerator j))) := by
    have e : ∀ f : A →ₐ[k] B, Ideal.span (Set.range (fun j => f (C.firstGenerator j))) =
        Ideal.map f (Ideal.span (Set.range C.firstGenerator)) := by
      intro f
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e, e, h0]
    simp only [Ideal.map_mul, Ideal.map_pow, P.map_first_ideal_eq, P.map_second_ideal_eq]
  have hspan : Submodule.span B (Set.range (fun j => algebraMap B (FractionRing B) (P.a₁ (C.firstGenerator j)))) =
      Submodule.span B (Set.range (fun j => algebraMap B (FractionRing B) (P.a₂ (C.firstGenerator j)))) := by
    have key : ∀ f : A →ₐ[k] B,
        Submodule.span B (Set.range (fun j => algebraMap B (FractionRing B) (f (C.firstGenerator j)))) =
          Submodule.map (Algebra.linearMap B (FractionRing B)) (Ideal.span (Set.range (fun j => f (C.firstGenerator j)))) := by
      intro f
      show _ = Submodule.map _ (Submodule.span B _)
      rw [← Submodule.span_image, ← Set.range_comp]
      rfl
    rw [key, key, hIdeal]
  have X12 := cross_inverse_mem_of_span_eq (Algebra.adjoin B (P.φ₁ '' (C.firstChart i : Set (FractionRing A))))
    (Algebra.adjoin B (P.φ₂ '' (C.firstChart i' : Set (FractionRing A)))) hspan ⟨i, rfl⟩ ⟨i', rfl⟩
    F1.2.2.2.1 F2.2.2.2.1 F1.1 F1.2.1 F2.2.1 F2.2.2.1
  have X21 := cross_inverse_mem_of_span_eq (Algebra.adjoin B (P.φ₂ '' (C.firstChart i' : Set (FractionRing A))))
    (Algebra.adjoin B (P.φ₁ '' (C.firstChart i : Set (FractionRing A)))) hspan.symm ⟨i', rfl⟩ ⟨i, rfl⟩
    F2.2.2.2.1 F1.2.2.2.1 F2.1 F2.2.1 F1.2.1 F1.2.2.1
  have hg₁ : P.φ₁ (C.secondGenerator i l) ∈ P.φ₁ '' Set.range (C.secondGenerator i) :=
    Set.mem_image_of_mem _ ⟨l, rfl⟩
  have hg₂ : P.φ₂ (C.secondGenerator i' l') ∈ P.φ₂ '' Set.range (C.secondGenerator i') :=
    Set.mem_image_of_mem _ ⟨l', rfl⟩
  have hnn' : Submodule.span (Algebra.adjoin B ((P.φ₂ '' (C.firstChart i' : Set (FractionRing A))) ∪
        P.φ₁ '' (C.firstChart i : Set (FractionRing A)))) (P.φ₂ '' Set.range (C.secondGenerator i')) =
      Submodule.span (Algebra.adjoin B ((P.φ₂ '' (C.firstChart i' : Set (FractionRing A))) ∪
        P.φ₁ '' (C.firstChart i : Set (FractionRing A)))) (P.φ₁ '' Set.range (C.secondGenerator i)) := by
    rw [Set.union_comm]; exact hnn.symm
  obtain ⟨u₂, hu₂, w₂, hw₂, e₂, hD₂⟩ := exists_inverse_adjoin_union_eq_of_span_eq _ _ _ _ C₁ C₂
    X12.1 X12.2.1 X12.2.2.1 X12.2.2.2 R1.2.1 R2.2.1 hg₁ hg₂ R1.2.2.2.2.1 R2.2.2.2.2.1
    R1.2.2.1 R2.2.2.1 R1.1 R2.2.2.2.1 hnn
  obtain ⟨u₁, hu₁, w₁, hw₁, e₁, hD₁⟩ := exists_inverse_adjoin_union_eq_of_span_eq _ _ _ _ C₂ C₁
    X21.1 X21.2.1 X21.2.2.1 X21.2.2.2 R2.2.1 R1.2.1 hg₂ hg₁ R2.2.2.2.2.1 R1.2.2.2.2.1
    R2.2.2.1 R1.2.2.1 R2.1 R1.2.2.2.1 hnn'
  have hDv : Dv = Algebra.adjoin B ((C₁ : Set (FractionRing B)) ∪ C₂) := le_antisymm
    (Algebra.adjoin_mono (Set.union_subset_union Algebra.subset_adjoin Algebra.subset_adjoin))
    (Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.adjoin_mono Set.subset_union_left hx)
      (fun x hx => Algebra.adjoin_mono Set.subset_union_right hx)))
  rw [Set.union_comm (C₂ : Set (FractionRing B)) C₁] at hw₁ hD₁
  have hDcl : ∀ z : FractionRing B, IsIntegral Dv z → z ∈ Dv := by
    rw [hDv, hD₂]
    exact mem_adjoin_inv_of_isIntegral C₂ R2.2.2.2.1 hu₂ e₂
  have hDfg : Dv.FG := by
    rw [hDv, hD₂]
    exact adjoin_union_finite_fg C₂ R2.2.2.2.2.2 {w₂} (Set.finite_singleton _)
  haveI hDft : Algebra.FiniteType B Dv := (Subalgebra.fg_iff_finiteType _).1 hDfg
  have hDk : (letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra;
      Algebra.FiniteType k Dv) := by
    letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra
    haveI : IsScalarTower k B Dv := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact Algebra.FiniteType.trans (S := B) inferInstance hDft
  have hDic : IsIntegrallyClosed Dv := by
    haveI : IsLocalization (nonZeroDivisors Dv) (FractionRing B) := isLocalization_nonZeroDivisors_subalgebra Dv
    rw [isIntegrallyClosed_iff (FractionRing B)]
    intro x hx
    exact ⟨⟨x, hDcl x hx⟩, rfl⟩
  refine ⟨hDcl, Algebra.FiniteType.isNoetherianRing B Dv, hDk, hDic,
    ⟨u₁, hu₁, w₁, by rw [hDv]; exact hw₁, e₁, hDv.trans hD₁⟩,
    ⟨u₂, hu₂, w₂, by rw [hDv]; exact hw₂, e₂, hDv.trans hD₂⟩,
    R1.2.2.2.1, R2.2.2.2.1, hDfg, R1.2.2.2.2.2, R2.2.2.2.2.2⟩

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
