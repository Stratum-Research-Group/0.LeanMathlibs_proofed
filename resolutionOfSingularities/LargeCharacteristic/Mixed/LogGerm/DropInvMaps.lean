import LargeCharacteristic.Mixed.LogGerm.DropLevel
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.CentreIdealFacts

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SeriesExt

variable {σ k : Type*} [Field k]

private theorem logDropInvMaps_seriesMaximalIdeal_le_span [Fintype σ] :
    seriesMaximalIdeal σ k ≤ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ k)) := by
  classical
  intro F hF
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | b ≠ 0} → b ≤ c → c ∈ {b : σ →₀ ℕ | b ≠ 0} := by
    intro b c hb hbc hc
    rw [hc] at hbc
    exact hb (nonpos_iff_eq_zero.1 hbc)
  have h1 : F ∈ Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k)) ''
      {b : σ →₀ ℕ | b ≠ 0}) := by
    refine (centreIdeal_mem_span_monomial_iff hU F).2 fun b hb hb0 => hb ?_
    rw [hb0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 hF
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hb
  have ht' : b t ≠ 0 := by simpa using ht
  have hsplit : (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) =
      MvPowerSeries.X t * MvPowerSeries.monomial (b - Finsupp.single t 1) 1 := by
    rw [← pow_one (MvPowerSeries.X t), MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht'))]
  show (MvPowerSeries.monomial b (1 : k) : MvPowerSeries σ k) ∈ Ideal.span (Set.range _)
  rw [hsplit]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem logDropInvMaps_series_ext {C : Type*} [Finite σ] [CommRing C] [IsLocalRing C]
    [IsAdicComplete (maximalIdeal C) C] {A B : MvPowerSeries σ k →+* C}
    (hC : A.comp MvPowerSeries.C = B.comp MvPowerSeries.C)
    (hX : ∀ s, A (MvPowerSeries.X s) = B (MvPowerSeries.X s))
    (hm : ∀ s, A (MvPowerSeries.X s) ∈ maximalIdeal C) : A = B := by
  have : Fintype σ := Fintype.ofFinite σ
  have hmap : ∀ Φ : MvPowerSeries σ k →+* C, (∀ s, Φ (MvPowerSeries.X s) ∈ maximalIdeal C) →
      ∀ n : ℕ, (seriesMaximalIdeal σ k ^ n).map Φ ≤ maximalIdeal C ^ n := by
    intro Φ hΦ n
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    rw [Ideal.map_le_iff_le_comap]
    refine le_trans logDropInvMaps_seriesMaximalIdeal_le_span ?_
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    exact hΦ t
  obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (A.comp MvPowerSeries.C) (maximalIdeal C)
    (fun s => A (MvPowerSeries.X s)) hm
  have hA := huniq A ⟨rfl, fun s => rfl, hmap A hm⟩
  have hB := huniq B ⟨hC.symm, fun s => (hX s).symm, hmap B fun s => hX s ▸ hm s⟩
  rw [hA, hB]

end SeriesExt

section DropInvMaps

open Descent

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

variable {p₀ d : ℕ} {g : Gauge (d + 2)} {u : Fin f → D} {w : Fin a → ℚ}

private theorem logDropInvMaps_mk_e (j : Fin s) : logStratumMk D e (e j) = 0 := by
  rw [logStratumMk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩)

variable [IsNoetherianRing D] [Nontrivial (logStratum D e)]

private abbrev logDropInvMapsChi (e : Fin s → D) [Nontrivial (logStratum D e)] :
    D →+* Completion (logStratum D e) :=
  (algebraMap _ _).comp (logStratumMk D e)

private theorem logDropInvMaps_chi_e (j : Fin s) : logDropInvMapsChi e (e j) = 0 := by
  show algebraMap (logStratum D e) (Completion (logStratum D e)) (logStratumMk D e (e j)) = 0
  rw [logDropInvMaps_mk_e, map_zero]

private theorem logDropInvMaps_psi_mem (z : logVertexAlgebra x Y e N nY nE) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (logDropInvMapsChi e) (z : Laurent D 1) ∈
      vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      apply Algebra.subset_adjoin
      left; left
      simp [Laurent.tau, Laurent.monomial]
    · apply Algebra.subset_adjoin
      left; right
      exact ⟨i, by simp [Laurent.monomial]⟩
    · apply Algebra.subset_adjoin
      right
      exact ⟨j, by simp [Laurent.monomial]⟩
    · simp only [Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
      erw [logDropInvMaps_chi_e j]
      rw [AddMonoidAlgebra.single_zero]
      exact zero_mem _
  | algebraMap r =>
    have : AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (logDropInvMapsChi e)
        (algebraMap D (Laurent D 1) r) =
        algebraMap (Completion (logStratum D e)) (Laurent (Completion (logStratum D e)) 1)
          (logDropInvMapsChi e r) := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

private def logDropInvMapsPsi : logVertexAlgebra x Y e N nY nE →+*
    vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY :=
  ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (logDropInvMapsChi e)).comp
    (logVertexAlgebra x Y e N nY nE).val.toRingHom).codRestrict _ fun z => logDropInvMaps_psi_mem z

theorem logDropInvMaps_psi :
    ∃ ψ : logVertexAlgebra x Y e N nY nE →+* Descent.vertexAlgebraE
        (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY,
      ψ (logVertexT x Y e N nY nE) = vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY ∧
      (∀ i, ψ (logVertexX x Y e N nY nE i) = vertexX
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i) ∧
      (∀ j, ψ (logVertexY x Y e N nY nE j) = vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j) ∧
      (∀ j, ψ (logVertexE x Y e N nY nE j) = 0) ∧
      ∀ d' : D, ψ (algebraMap D _ d') = algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e d')) := by
  refine ⟨logDropInvMapsPsi, ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun d' => ?_⟩
  · apply Subtype.ext
    simp [logDropInvMapsPsi, logVertexT, vertexT, Laurent.tau, Laurent.monomial]
  · apply Subtype.ext
    simp [logDropInvMapsPsi, logVertexX, vertexX, Laurent.monomial]
  · apply Subtype.ext
    simp [logDropInvMapsPsi, logVertexY, vertexY, Laurent.monomial]
  · apply Subtype.ext
    show AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (logDropInvMapsChi e)
        (AddMonoidAlgebra.single (fun _ => -(nE j : ℤ)) (e j)) = 0
    simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
    erw [logDropInvMaps_chi_e j]
    exact AddMonoidAlgebra.single_zero _
  · apply Subtype.ext
    simp [logDropInvMapsPsi, AddMonoidAlgebra.coe_algebraMap]

end DropInvMaps

section DropInvComap

open Descent

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

variable {p₀ d : ℕ} {g : Gauge (d + 2)} {u : Fin f → D} {w : Fin a → ℚ}

private theorem logDropInvMaps_monomialIdeal_le {R C : Type*} [CommRing R] [CommRing C]
    (φ : R →+* C) (P : Ideal C) {k : ℕ} (z : Fin k → R) (n : Fin k → ℕ) {l : ℕ} (hl : 1 ≤ l)
    (hz : ∀ i, φ (z i) ∈ P) : valuativeMonomialIdeal z n l ≤ P.comap φ := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨β, hβ, rfl⟩
  have hne : ∑ i, n i * β i ≠ 0 := by omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hβi : β i ≠ 0 := fun h => hi (by rw [h, mul_zero])
  rw [SetLike.mem_coe, Ideal.mem_comap, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine Ideal.mul_mem_right _ _ ?_
  rw [map_pow]
  exact Ideal.pow_mem_of_mem _ (hz i) _ (Nat.pos_of_ne_zero hβi)

private theorem logDropInvMaps_alg_mul_T (k : ℕ) (c : D) (z : logVertexAlgebra x Y e N nY nE)
    (hz : (z : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) c = z * logVertexT x Y e N nY nE ^ k := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hz]
  show algebraMap D (Laurent D 1) c =
    Laurent.monomial (fun _ => -(k : ℤ)) c * Laurent.tau (0 : Fin 1) ^ k
  rw [Laurent.monomial, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  simp

variable [IsNoetherianRing D] [Nontrivial (logStratum D e)]

theorem logDropInvMaps_comap (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    {C : Type*} [CommRing C] [IsLocalRing C]
    (ψ : logVertexAlgebra x Y e N nY nE →+* Descent.vertexAlgebraE
        (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)
    (hψT : ψ (logVertexT x Y e N nY nE) = vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY)
    (hψX : ∀ i, ψ (logVertexX x Y e N nY nE i) = vertexX
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i)
    (hψY : ∀ j, ψ (logVertexY x Y e N nY nE j) = vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j)
    (hψE : ∀ j, ψ (logVertexE x Y e N nY nE j) = 0)
    (hψD : ∀ d' : D, ψ (algebraMap D _ d') = algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e d')))
    (h : Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j))
      N nY →+* C)
    (hT : h (vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY) = 0)
    (hY : ∀ j, h (vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j) ∈
      maximalIdeal C)
    (hu : ∀ k, h (algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e (u k)))) ∈ maximalIdeal C) :
    (maximalIdeal C).comap (h.comp ψ) = logVertexIdeal x Y e N nY nE := by
  set φ := h.comp ψ with hφ
  have hspan := hS.lift.1
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i => by
    rw [← hspan]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j => by
    rw [← hspan]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hem : ∀ j, e j ∈ maximalIdeal D := hS.germ.mem_maximalIdeal
  have hV := logVertexIdeal_isMaximal x Y e N nY nE hxm hYm hem
  have hT0 : φ (logVertexT x Y e N nY nE) ∈ maximalIdeal C := by
    rw [hφ, RingHom.comp_apply, hψT, hT]
    exact zero_mem _
  have hY0 : ∀ j, φ (logVertexY x Y e N nY nE j) ∈ maximalIdeal C := fun j => by
    rw [hφ, RingHom.comp_apply, hψY]
    exact hY j
  have hE0 : ∀ j, φ (logVertexE x Y e N nY nE j) ∈ maximalIdeal C := fun j => by
    rw [hφ, RingHom.comp_apply, hψE, map_zero]
    exact zero_mem _
  have hZ0 : ∀ k, φ (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) k) ∈
      maximalIdeal C := fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact hY0 j
    · rw [Fin.append_right]; exact hE0 j
  have hX0 : ∀ i, φ (logVertexX x Y e N nY nE i) ∈ maximalIdeal C := fun i => by
    obtain ⟨M, c', hc', heq⟩ := logDropLevel_vertex_equation hS i
    have hN : 1 ≤ N := hS.N_pos
    have hsum : φ (∑ l ∈ Finset.Icc 1 M, c' l * logVertexX x Y e N nY nE i ^ (M - l)) ∈
        maximalIdeal C := by
      rw [map_sum]
      refine Ideal.sum_mem _ fun l hl => ?_
      obtain ⟨hl1, -⟩ := Finset.mem_Icc.1 hl
      rw [map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      exact logDropInvMaps_monomialIdeal_le φ (maximalIdeal C) _ _ (Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) (by omega))) hZ0 (hc' l)
    have hpow : φ (logVertexX x Y e N nY nE i) ^ M ∈ maximalIdeal C := by
      have h2 := congrArg φ heq
      rw [map_add, map_zero, map_pow] at h2
      rw [eq_neg_of_add_eq_zero_left h2]
      exact neg_mem hsum
    exact (maximalIdeal.isMaximal C).isPrime.mem_of_pow_mem M hpow
  have hmD : maximalIdeal D ≤ (maximalIdeal C).comap (φ.comp (algebraMap D _)) := by
    rw [← hspan, Ideal.span_le]
    rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply,
        logDropInvMaps_alg_mul_T N (x i) (logVertexX x Y e N nY nE i) rfl, map_mul]
      exact Ideal.mul_mem_right _ _ (hX0 i)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply,
        logDropInvMaps_alg_mul_T (nY j) (Y j) (logVertexY x Y e N nY nE j) rfl, map_mul]
      exact Ideal.mul_mem_right _ _ (hY0 j)
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, hφ, RingHom.comp_apply, hψD]
      exact hu k
    · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply,
        logDropInvMaps_alg_mul_T (nE j) (e j) (logVertexE x Y e N nY nE j) rfl, map_mul]
      exact Ideal.mul_mem_right _ _ (hE0 j)
  have hle : logVertexIdeal x Y e N nY nE ≤ (maximalIdeal C).comap φ := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      exact hmD hc
    · rw [Ideal.span_le]
      intro z hz
      rcases hz with ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact hT0
      · exact hX0 i
      · exact hY0 j
      · exact hE0 j
  exact (hV.eq_of_le (Ideal.comap_ne_top φ (maximalIdeal.isMaximal C).ne_top) hle).symm

end DropInvComap

end LargeCharacteristic.Mixed

end
