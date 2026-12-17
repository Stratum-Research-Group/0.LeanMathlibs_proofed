import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeEquationG

theorem dropBridgeEquationG_level_mono {R : Type*} [CommRing R] {t : ℕ} (z : Fin t → R)
    {ω ω' : Fin t → ℝ} (hω : ∀ k, ω k ≤ ω' k) (a : ℝ) :
    valuativeLevel z ω a ≤ valuativeLevel z ω' a := by
  intro g hg v hv h0 r hr hz
  exact hg v hv h0 r hr fun k =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (hω k) hr)) (hz k)

section Component

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [Algebra A H]
  (𝒜 : ℕ → Submodule A H) [GradedAlgebra 𝒜]

theorem dropBridgeEquationG_monomial_le {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    {t : ℕ} (z : Fin t → R) (n : Fin t → ℕ) (k : ℕ) :
    valuativeMonomialIdeal (fun i => φ (z i)) n k ≤ (valuativeMonomialIdeal z n k).map φ := by
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have : ∏ i, φ (z i) ^ β i = φ (∏ i, z i ^ β i) := by simp [map_prod, map_pow]
  rw [SetLike.mem_coe, this]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨β, hβ, rfl⟩)

theorem dropBridgeEquationG_monomial_isHomogeneous {t : ℕ} (z : Fin t → H) (dz : Fin t → ℕ)
    (hz : ∀ k, z k ∈ 𝒜 (dz k)) (n : Fin t → ℕ) (k : ℕ) :
    (valuativeMonomialIdeal z n k).IsHomogeneous 𝒜 := by
  refine Ideal.homogeneous_span 𝒜 _ ?_
  rintro _ ⟨β, -, rfl⟩
  exact ⟨_, SetLike.prod_pow_mem_graded 𝒜 dz z β fun k _ => hz k⟩

theorem dropBridgeEquationG_component {t : ℕ} (z : Fin t → H) (dz : Fin t → ℕ)
    (hz : ∀ k, z k ∈ 𝒜 (dz k)) (n : Fin t → ℕ) (K N : ℕ) {X : H} (hX : X ∈ 𝒜 N) {M : ℕ}
    {c : ℕ → coneCompletion 𝒜}
    (hc : ∀ l, c l ∈ valuativeMonomialIdeal (fun k => algebraMap H (coneCompletion 𝒜) (z k)) n
      (l * K))
    (heq : algebraMap H (coneCompletion 𝒜) X ^ M +
      ∑ l ∈ Finset.Icc 1 M, c l * algebraMap H (coneCompletion 𝒜) X ^ (M - l) = 0) :
    (X ^ M + ∑ l ∈ Finset.Icc 1 M, coneComponent 𝒜 (l * N) (c l) * X ^ (M - l) = 0) ∧
      ∀ l, coneComponent 𝒜 (l * N) (c l) ∈ valuativeMonomialIdeal z n (l * K) := by
  refine ⟨?_, fun l => coneComponent_mem_of_isHomogeneous_aux _
    (dropBridgeEquationG_monomial_isHomogeneous 𝒜 z dz hz n (l * K))
    (dropBridgeEquationG_monomial_le _ z n (l * K) (hc l)) (l * N)⟩
  have h := congrArg (coneComponent 𝒜 (M * N)) heq
  rw [coneComponent_add, coneComponent_sum, coneComponent_zero, ← map_pow,
    coneComponent_algebraMap_of_mem (SetLike.pow_mem_graded M hX), if_pos (smul_eq_mul M N)] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_Icc.1 hl
  rw [← map_pow, coneComponent_mul_algebraMap_of_mem (SetLike.pow_mem_graded (M - l) hX),
    smul_eq_mul, if_pos (Nat.mul_le_mul_right N (Nat.sub_le M l))]
  congr 2
  rw [← Nat.sub_mul]
  congr 1
  omega

end Component

section Cone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem dropBridgeEquationG_exists (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {ε' : Fin s → ℝ} (hε'0 : ∀ j, 0 ≤ ε' j)
    (hlev : ∀ i, logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∈
      valuativeLevel (Fin.append (fun j => logDropConeMk x Y e N nY nE
          (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
        (logDropConeE x Y e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1)
    (i : Fin m) {K : ℕ} (hK : 0 < K) (kY : Fin a → ℕ) (kE : Fin s → ℕ)
    (hkY : ∀ j, (w j : ℝ) = (kY j : ℝ) / K) (hkE : ∀ j, ε' j ≤ (kE j : ℝ) / K) :
    ∃ (M : ℕ) (c : ℕ → logGrRed x Y e N nY nE), 1 ≤ M ∧
      (∀ l, c l ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ),
        l * K ≤ ∑ j, b j * kY j + ∑ j, γ j * kE j ∧
        z = (∏ j, logGrRedMk x Y e N nY nE
            (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ^ b j) *
          ∏ j, logGrRedE x Y e N nY nE j ^ γ j}) ∧
      logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ M +
        ∑ l ∈ Finset.Icc 1 M,
          c l * logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ (M - l) = 0 := by
  classical
  have hdata := (logGrRed_isConeCompletionData hS.toIsLogConeData).1
  have := hS.germ.isNoetherianRing
  have : IsLocalRing (logConeBase x Y e N nY nE) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  obtain ⟨B, hB⟩ := coneCompletion_exists_bound (𝒜 := logGrRedGrading x Y e N nY nE)
  have : IsReduced (logDropCone x Y e N nY nE) :=
    coneCompletion_isReduced_of_bound hB hdata.reduced
  have : IsNoetherianRing (logDropCone x Y e N nY nE) :=
    coneCompletion_isNoetherianRing (𝒜 := logGrRedGrading x Y e N nY nE) hdata
  let z : Fin (a + s) → logGrRed x Y e N nY nE :=
    Fin.append (fun j => logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))
      (logGrRedE x Y e N nY nE)
  let dz : Fin (a + s) → ℕ := Fin.append nY nE
  have hz : ∀ k, z k ∈ logGrRedGrading x Y e N nY nE (dz k) := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [z, dz, Fin.append_left]
      exact Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, rfl⟩
    · simp only [z, dz, Fin.append_right]
      exact Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩
  have hX : logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
      logGrRedGrading x Y e N nY nE N :=
    Submodule.subset_span ⟨x i, logVertexX x Y e N nY nE i, rfl, rfl⟩
  let n : Fin (a + s) → ℕ := Fin.append kY kE
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hzc : Fin.append (fun j => logDropConeMk x Y e N nY nE
      (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
      (logDropConeE x Y e N nY nE) = fun k => logDropConeMk x Y e N nY nE (z k) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [z, Fin.append_left]
    · simp only [z, Fin.append_right, logDropConeE]
  have hweights : (fun k => (n k : ℝ) / K) = (1 / (K : ℝ)) • fun k => (n k : ℝ) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hlev' : logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∈
      valuativeLevel (fun k => logDropConeMk x Y e N nY nE (z k)) (fun k => (n k : ℝ)) (K : ℕ) := by
    have h1 := dropBridgeEquationG_level_mono _ (ω' := fun k => (n k : ℝ) / K)
      (fun k => Fin.addCases (fun j => by simp [n, hkY j]) (fun j => by simpa [n] using hkE j) k)
      1 (hlev i)
    rw [hzc, hweights, valuativeLevel_smul_weights _ _ _ (by positivity : (0 : ℝ) < 1 / (K : ℝ)),
      one_div_one_div] at h1
    exact h1
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation _ n K _).1 hlev'
  have hcomp := dropBridgeEquationG_component (logGrRedGrading x Y e N nY nE) z dz hz n K N hX hc heq
  refine ⟨M, fun l => coneComponent (logGrRedGrading x Y e N nY nE) (l * N) (c l), hM,
    fun l => ?_, hcomp.1⟩
  refine (show valuativeMonomialIdeal z n (l * K) ≤ _ from ?_) (hcomp.2 l)
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  refine Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), fun j => β (Fin.natAdd a j), ?_, ?_⟩
  · refine hβ.trans (le_of_eq ?_)
    rw [Fin.sum_univ_add]
    simp only [n, Fin.append_left, Fin.append_right, mul_comm]
  · rw [Fin.prod_univ_add]
    simp only [z, Fin.append_left, Fin.append_right]

end Cone

end DropBridgeEquationG

end LargeCharacteristic.Mixed

end
