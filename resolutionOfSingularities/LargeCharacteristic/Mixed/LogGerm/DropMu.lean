import LargeCharacteristic.Mixed.LogGerm.DropDefs
import LargeCharacteristic.Mixed.LogGerm.DropApprox

noncomputable section

universe u

open scoped Classical TensorProduct

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Nd3General

private theorem dropMu_cohenEquiv {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {σ : Type*} [Fintype σ]
    (ι : ResidueField A →+* A) (hι : ∀ c, residue A (ι c) = c)
    (hn : ringKrullDim A = (Fintype.card σ : ℕ)) (y : σ → A)
    (hy : Ideal.span (Set.range y) = maximalIdeal A) :
    ∃ Φ : MvPowerSeries σ (ResidueField A) →+* A, Φ.comp MvPowerSeries.C = ι ∧
      (∀ z, Φ (MvPowerSeries.X z) = y z) ∧ Function.Bijective Φ ∧
      ∀ n : ℕ, Ideal.map Φ (seriesMaximalIdeal σ (ResidueField A) ^ n) ≤ maximalIdeal A ^ n := by
  have hym : ∀ z, y z ∈ maximalIdeal A := fun z => hy ▸ Ideal.subset_span ⟨z, rfl⟩
  obtain ⟨Φ, ⟨hΦC, hΦX, hΦm⟩, -⟩ := substitution_existsUnique ι (maximalIdeal A) y hym
  let eσ : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let R := (MvPowerSeries.renameEquiv (ResidueField A) eσ).toRingEquiv
  let Φ' : MvPowerSeries (Fin (Fintype.card σ)) (ResidueField A) →+* A := Φ.comp R.toRingHom
  have hΦ'C : Φ'.comp MvPowerSeries.C = ι := by
    ext c
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.C c)) = ι c
    rw [MvPowerSeries.rename_C]
    exact RingHom.congr_fun hΦC c
  have hΦ'X : ∀ i, Φ' (MvPowerSeries.X i) = (y ∘ eσ) i := by
    intro i
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.X i)) = _
    rw [MvPowerSeries.rename_X, hΦX]
    rfl
  have hspan : Ideal.span (Set.range (y ∘ eσ)) = maximalIdeal A := by
    rw [Set.range_comp, eσ.range_eq_univ, Set.image_univ]
    exact hy
  have hbij := cohen_bijective ι hι hn (y ∘ eσ) hspan Φ' hΦ'C hΦ'X
  have hΦeq : Φ = Φ'.comp R.symm.toRingHom := by
    ext z
    show Φ z = Φ (R (R.symm z))
    rw [RingEquiv.apply_symm_apply]
  refine ⟨Φ, hΦC, hΦX, ?_, hΦm⟩
  rw [hΦeq]
  exact hbij.comp R.symm.bijective

private theorem dropMu_genericRank_congr {S : Type*} [CommRing S] [IsDomain S]
    {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (f : M ≃ₗ[S] M') : genericRank S M = genericRank S M' := by
  unfold genericRank
  exact LinearEquiv.finrank_eq (LinearEquiv.baseChange S (FractionRing S) M M' f)

end Nd3General

section Nd3Laurent

variable {D : Type u} [CommRing D]

private theorem dropMu_tau_pow (k : ℕ) :
    (Laurent.tau (0 : Fin 1) : Laurent D 1) ^ k = Laurent.monomial (fun _ => (k : ℤ)) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Laurent.monomial, AddMonoidAlgebra.one_def]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, Laurent.tau, Laurent.monomial, Laurent.monomial,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    funext i
    fin_cases i
    simp

private theorem dropMu_alg_mono (n : ℕ) (c : D) :
    algebraMap D (Laurent D 1) c =
      Laurent.monomial (fun _ => -(n : ℤ)) c * (Laurent.tau (0 : Fin 1)) ^ n := by
  rw [dropMu_tau_pow, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
    mul_one, AddMonoidAlgebra.coe_algebraMap]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  funext i
  simp

private theorem dropMu_tau_pow_isUnit (k : ℕ) :
    IsUnit ((Laurent.tau (0 : Fin 1) : Laurent D 1) ^ k) := by
  have h : (Laurent.tau (0 : Fin 1) : Laurent D 1) * Laurent.monomial (fun _ => -1) 1 = 1 := by
    rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
      mul_one, AddMonoidAlgebra.one_def]
    congr 1
    funext i
    fin_cases i
    simp
  exact IsUnit.pow k ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

variable {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
  (nE : Fin s → ℕ)

private theorem dropMu_algX (i : Fin m) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (x i) =
      logVertexX x Y e N nY nE i * logVertexT x Y e N nY nE ^ N := by
  apply Subtype.ext
  show algebraMap D (Laurent D 1) (x i) =
    Laurent.monomial (fun _ => -(N : ℤ)) (x i) * (Laurent.tau (0 : Fin 1)) ^ N
  exact dropMu_alg_mono N (x i)

private theorem dropMu_algY (j : Fin a) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (Y j) =
      logVertexY x Y e N nY nE j * logVertexT x Y e N nY nE ^ nY j := by
  apply Subtype.ext
  show algebraMap D (Laurent D 1) (Y j) =
    Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j) * (Laurent.tau (0 : Fin 1)) ^ nY j
  exact dropMu_alg_mono (nY j) (Y j)

private theorem dropMu_algE (j : Fin s) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  show algebraMap D (Laurent D 1) (e j) =
    Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) * (Laurent.tau (0 : Fin 1)) ^ nE j
  exact dropMu_alg_mono (nE j) (e j)

private theorem dropMu_T_pow_mul_eq_zero {k : ℕ} {b : logVertexAlgebra x Y e N nY nE}
    (h : logVertexT x Y e N nY nE ^ k * b = 0) : b = 0 := by
  have h' : (Laurent.tau (0 : Fin 1) : Laurent D 1) ^ k * (b : Laurent D 1) = 0 :=
    congrArg Subtype.val h
  exact Subtype.ext ((dropMu_tau_pow_isUnit k).mul_right_eq_zero.1 h')

private def dropMuW : Ideal (logVertexAlgebra x Y e N nY nE) :=
  Ideal.span ({logVertexT x Y e N nY nE} ∪ Set.range (logVertexY x Y e N nY nE) ∪
    {z | ∃ j, 0 < nE j ∧ z = logVertexE x Y e N nY nE j})

private theorem dropMu_T_mem_W : logVertexT x Y e N nY nE ∈ dropMuW x Y e N nY nE :=
  Ideal.subset_span (Or.inl (Or.inl rfl))

private theorem dropMu_alg_z (k : Fin (a + s)) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (Fin.append Y e k) =
      Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) k *
        logVertexT x Y e N nY nE ^ (Fin.append nY nE k) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    exact dropMu_algY x Y e N nY nE j
  · simp only [Fin.append_right]
    exact dropMu_algE x Y e N nY nE j

private theorem dropMu_z_mem (k : Fin (a + s)) (hk : 0 < Fin.append nY nE k) :
    Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) k ∈
      dropMuW x Y e N nY nE := by
  revert hk
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · intro _
    simp only [Fin.append_left]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  · intro hj
    simp only [Fin.append_right] at hj ⊢
    exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)

private theorem dropMu_monomial_mem (hN : 0 < N) {l : ℕ} (hl : 1 ≤ l) {g : D}
    (hg : g ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) g ∈
      Ideal.span {logVertexT x Y e N nY nE ^ (l * N)} * dropMuW x Y e N nY nE := by
  set T := logVertexT x Y e N nY nE with hT
  set z' := Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) with hz'
  set n := Fin.append nY nE with hn
  set W := dropMuW x Y e N nY nE with hW
  suffices h : valuativeMonomialIdeal (Fin.append Y e) n (l * N) ≤
      (Ideal.span {T ^ (l * N)} * W).comap (algebraMap D (logVertexAlgebra x Y e N nY nE)) from
    h hg
  unfold valuativeMonomialIdeal
  rw [Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_prod]
  have hprod : ∏ i, algebraMap D (logVertexAlgebra x Y e N nY nE) (Fin.append Y e i ^ β i) =
      (∏ i, z' i ^ β i) * T ^ (∑ i, n i * β i) := by
    simp only [map_pow, dropMu_alg_z, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  set dd := ∑ i, n i * β i with hdd
  have hsplit : T ^ dd = T ^ (l * N) * T ^ (dd - l * N) := by
    rw [← pow_add, Nat.add_sub_cancel' hβ]
  rw [hsplit, show (∏ i, z' i ^ β i) * (T ^ (l * N) * T ^ (dd - l * N)) =
    T ^ (l * N) * ((∏ i, z' i ^ β i) * T ^ (dd - l * N)) by ring]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ?_
  by_cases hlt : l * N < dd
  · exact Ideal.mul_mem_left _ _
      (Ideal.pow_mem_of_mem W (dropMu_T_mem_W x Y e N nY nE) _ (by omega))
  · have hpos : 0 < l * N := Nat.mul_pos (by omega) hN
    have hne : dd ≠ 0 := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hni : 0 < n i := Nat.pos_of_ne_zero (fun h => hi (by rw [h, zero_mul]))
    have hbi : β i ≠ 0 := fun h => hi (by rw [h, mul_zero])
    have hzi : z' i ^ β i ∈ W :=
      Ideal.pow_mem_of_mem W (dropMu_z_mem x Y e N nY nE i hni) _ (Nat.pos_of_ne_zero hbi)
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Ideal.mul_mem_right _ _ hzi

private theorem dropMu_X_mem_radical [IsReduced D] [IsNoetherianRing D] (hN : 0 < N)
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ))
      ((N : ℕ) : ℝ)) (i : Fin m) :
    logVertexX x Y e N nY nE i ∈ (dropMuW x Y e N nY nE).radical := by
  obtain ⟨M, c, hM, hc, heq⟩ :=
    (valuativeLevel_iff_equation (Fin.append Y e) (Fin.append nY nE) N (x i)).1 (hx i)
  set T := logVertexT x Y e N nY nE with hT
  set X' := logVertexX x Y e N nY nE i with hX'
  set W := dropMuW x Y e N nY nE with hW
  have hcl : ∀ l, ∃ c' : logVertexAlgebra x Y e N nY nE, 1 ≤ l →
      c' ∈ W ∧ algebraMap D (logVertexAlgebra x Y e N nY nE) (c l) = T ^ (l * N) * c' := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨c', hc', h⟩ :=
        Ideal.mem_span_singleton_mul.1 (dropMu_monomial_mem x Y e N nY nE hN hl (hc l))
      exact ⟨c', fun _ => ⟨hc', h.symm⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose cc hcc using hcl
  have hmap := congrArg (algebraMap D (logVertexAlgebra x Y e N nY nE)) heq
  rw [map_add, map_sum, map_zero, map_pow, dropMu_algX] at hmap
  have hterm : ∀ l ∈ Finset.Icc 1 M,
      algebraMap D (logVertexAlgebra x Y e N nY nE) (c l * x i ^ (M - l)) =
        T ^ (N * M) * (cc l * X' ^ (M - l)) := by
    intro l hl
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    rw [map_mul, map_pow, dropMu_algX, (hcc l hl1).2]
    have e1 : N * M = l * N + N * (M - l) := by
      zify [hlM]
      ring
    rw [e1, pow_add, mul_pow, ← pow_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hmap
  have h2 : T ^ (N * M) * (X' ^ M + ∑ l ∈ Finset.Icc 1 M, cc l * X' ^ (M - l)) = 0 := by
    rw [← hmap, mul_pow, ← pow_mul]
    ring
  have h3 := dropMu_T_pow_mul_eq_zero x Y e N nY nE h2
  refine ⟨M, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h3]
  refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
  exact Ideal.mul_mem_right _ _ (hcc l (Finset.mem_Icc.1 hl).1).1

end Nd3Laurent

section Nd3Cone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

private theorem dropMu_append_weights :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun k => ((Fin.append nY nE k : ℕ) : ℝ) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp

private theorem dropMu_coneData (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    IsLogConeData (e := e) p₀ (d + 2) x Y u N nY nE where
  germ := hS.germ
  preLift := IsLogGermLift.isLogPreLift g hS.germ hS.lift
  N_pos := hS.N_pos
  nY_pos := fun j => by
    have h := (hS.lift.2.2.1 j).1
    rw [hS.w_eq j] at h
    rcases Nat.eq_zero_or_pos (nY j) with h0 | h0
    · rw [h0] at h
      simp at h
    · exact h0
  mem := fun i => by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
    have h := hS.mem.2 i
    have hw : (Fin.append (fun j => ((w j : ℚ) : ℝ)) fun j => ((logEpStar D e g g j : ℚ) : ℝ)) =
        (1 / (N : ℝ)) • Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ) := by
      funext k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hS.w_eq j]
        push_cast
        ring
      · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hS.ep_eq j]
        push_cast
        ring
    rw [hw, valuativeLevel_smul_weights _ _ _ (by positivity)] at h
    have e1 : (1 : ℝ) / (1 / (N : ℝ)) = (N : ℝ) := by field_simp
    rwa [e1] at h
  allowed := by
    rcases hS.allowed with h | h
    · left
      by_contra hne
      push Not at hne
      apply h
      funext j
      have := hS.ep_eq j
      rw [Nat.le_zero.1 (hne j)] at this
      simpa using this
    · right
      exact h

end Nd3Cone

section Nd3Abstract

private theorem dropMu_rank_eq {R S G Q : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [IsNoetherianRing S] [IsLocalRing S] [CommRing G] [CommRing Q]
    [IsNoetherianRing Q] [IsLocalRing Q]
    (χ : R →+* S) (hχ : Function.Injective χ) (φ : R →+* G) (hφ : φ.Finite)
    (ψ : S →+* Q) (ιG : G →+* Q) (hcomm : ψ.comp χ = ιG.comp φ)
    (I : Ideal S) (hIfg : I.FG) [IsAdicComplete I S] (hIm : I ≤ maximalIdeal S)
    (hIQ : I.map ψ ≤ maximalIdeal Q)
    (happrox : ∀ q : Q, ∃ g : G, q - ιG g ∈ I.map ψ)
    (htrunc : ∀ (n : ℕ) (z : S), ∃ r : R, z - χ r ∈ I ^ n)
    (hfaith : ∀ (n : ℕ) (g : G), ιG g ∈ (I ^ n).map ψ → g ∈ ((I ^ n).comap χ).map φ) :
    ψ.Finite ∧ (letI := ψ.toModule; genericRank S Q) = (letI := φ.toModule; genericRank R G) := by
  let _ : Algebra R S := χ.toAlgebra
  let _ : Algebra R G := φ.toAlgebra
  let _ : Algebra S Q := ψ.toAlgebra
  have : Module.Finite R G := hφ
  have hcomm' : ∀ r, ψ (χ r) = ιG (φ r) := fun r => RingHom.congr_fun hcomm r
  let B : S →+ G →+ Q := (AddMonoidHom.mul.compl₂ ιG.toAddMonoidHom).comp ψ.toAddMonoidHom
  have hB : ∀ s g, B s g = ψ s * ιG g := fun _ _ => rfl
  let Φ0 : S ⊗[R] G →+ Q := TensorProduct.liftAddHom B (by
    intro r s g
    rw [hB, hB, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
    show ψ (χ r) * ψ s * ιG g = ψ s * (ιG (φ r) * ιG g)
    rw [hcomm']
    ring)
  have hΦ0 : ∀ s g, Φ0 (s ⊗ₜ[R] g) = ψ s * ιG g := fun s g => by
    simp only [Φ0, TensorProduct.liftAddHom_tmul, hB]
  let Φ : S ⊗[R] G →ₗ[S] Q :=
    { toFun := Φ0
      map_add' := Φ0.map_add
      map_smul' := by
        intro s z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul s' g =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, hΦ0, hΦ0, RingHom.id_apply, Algebra.smul_def,
            map_mul]
          show ψ s * ψ s' * ιG g = ψ s * (ψ s' * ιG g)
          ring
        | add z1 z2 h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add] }
  have hΦ : ∀ s g, Φ (s ⊗ₜ[R] g) = ψ s * ιG g := hΦ0

  obtain ⟨k, gs, hgs⟩ := Module.Finite.exists_fin (R := R) (M := G)
  have hE : ⨅ n : ℕ, I ^ n • (⊤ : Submodule S Q) = ⊥ := by
    refine eq_bot_iff.2 fun q hq => ?_
    rw [Submodule.mem_iInf] at hq
    have hm : q ∈ ⨅ n : ℕ, maximalIdeal Q ^ n := by
      rw [Submodule.mem_iInf]
      intro n
      have h := hq n
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h
      have hle : (I ^ n).map (algebraMap S Q) ≤ maximalIdeal Q ^ n := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hIQ n
      exact hle h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Q).ne_top] at hm
    exact hm
  have hspanG : ∀ g0 : G, ιG g0 ∈ Submodule.span S (Set.range (ιG ∘ gs)) := by
    intro g0
    have hg0' : g0 ∈ Submodule.span R (Set.range gs) := hgs ▸ Submodule.mem_top
    induction hg0' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y1 y2 _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul r y _ hy =>
      rw [Algebra.smul_def, map_mul]
      show ιG (φ r) * ιG y ∈ _
      rw [← hcomm']
      show (χ r) • ιG y ∈ _
      exact Submodule.smul_mem _ _ hy
  have hspan : Submodule.span S (Set.range (ιG ∘ gs)) ⊔ I • (⊤ : Submodule S Q) = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨g0, hg0⟩ := happrox q
    have h1 := hspanG g0
    have h2 : q - ιG g0 ∈ I • (⊤ : Submodule S Q) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      exact hg0
    have hq : q = ιG g0 + (q - ιG g0) := by ring
    rw [hq]
    exact Submodule.add_mem_sup h1 h2
  have hsp := completeNakayama_span_eq_top I hIfg hE (ιG ∘ gs) hspan
  have hfinQ : Module.Finite S Q := by
    refine ⟨⟨Finset.univ.image (ιG ∘ gs), ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hsp
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(1 : S) ⊗ₜ[R] gs i, ?_⟩
    rw [hΦ, map_one, one_mul]
    rfl

  have hH : IsHausdorff I (S ⊗[R] G) := by
    refine IsHausdorff.of_le_jacobson I _ (hIm.trans ?_)
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine hH.haus z fun n => ?_
    rw [SModEq.zero]
    have happ : ∀ z : S ⊗[R] G, ∃ g : G, z - (1 : S) ⊗ₜ[R] g ∈ I ^ n • (⊤ : Submodule S (S ⊗[R] G)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul s' g' =>
        obtain ⟨r, hr⟩ := htrunc n s'
        refine ⟨r • g', ?_⟩
        have h1 : (1 : S) ⊗ₜ[R] (r • g') = (χ r) • ((1 : S) ⊗ₜ[R] g') := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul,
            mul_one, mul_one]
          rfl
        rw [h1, show s' ⊗ₜ[R] g' = s' • ((1 : S) ⊗ₜ[R] g') by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], ← sub_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      | add z1 z2 h1 h2 =>
        obtain ⟨g1, hg1⟩ := h1
        obtain ⟨g2, hg2⟩ := h2
        refine ⟨g1 + g2, ?_⟩
        rw [TensorProduct.tmul_add]
        convert add_mem hg1 hg2 using 1
        abel
    obtain ⟨g0, hg0⟩ := happ z
    have hΦI : ∀ y ∈ I ^ n • (⊤ : Submodule S (S ⊗[R] G)), Φ y ∈ (I ^ n).map ψ := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun r hr y' _ => ?_)
        (fun y1 y2 h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      rw [Φ.map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
    have hgI : ιG g0 ∈ (I ^ n).map ψ := by
      have h := hΦI _ hg0
      rw [map_sub, hz, zero_sub, neg_mem_iff, hΦ, map_one, one_mul] at h
      exact h
    have hg := hfaith n g0 hgI
    have h1g : (1 : S) ⊗ₜ[R] g0 ∈ I ^ n • (⊤ : Submodule S (S ⊗[R] G)) := by
      have hg' : g0 ∈ ((I ^ n).comap χ) • (⊤ : Submodule R G) := by
        rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
        exact hg
      refine Submodule.smul_induction_on hg' (fun r hr g' _ => ?_)
        (fun y1 y2 h1 h2 => by rw [TensorProduct.tmul_add]; exact add_mem h1 h2)
      have h1 : (1 : S) ⊗ₜ[R] (r • g') = (χ r) • ((1 : S) ⊗ₜ[R] g') := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul,
          mul_one, mul_one]
        rfl
      rw [h1]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    have hz' : z = (z - (1 : S) ⊗ₜ[R] g0) + (1 : S) ⊗ₜ[R] g0 := by abel
    rw [hz']
    exact add_mem hg0 h1g
  refine ⟨hfinQ, ?_⟩
  have hrank := genericRank_baseChange (R := R) (R' := S) hχ (E := G)
  have hiso := dropMu_genericRank_congr (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)
  show genericRank S Q = genericRank R G
  rw [← hrank, hiso]

end Nd3Abstract

section Nd3Flat

variable {ρ τ κ : Type*} [Field κ]

private theorem dropMu_flat_C (b : MvPowerSeries ρ κ) :
    solveCoreFlat ρ τ κ (MvPowerSeries.C b) =
      MvPowerSeries.rename (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) b := by
  ext m
  rw [solveCoreFlat_coeff, MvPowerSeries.coeff_C]
  by_cases h : (Finsupp.sumFinsuppEquivProdFinsupp m).2 = 0
  · have hm : m = Finsupp.embDomain (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)
        (Finsupp.sumFinsuppEquivProdFinsupp m).1 := by
      ext z
      rcases z with y | y
      · rw [show (Sum.inl y : ρ ⊕ τ) = (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) y from rfl,
          Finsupp.embDomain_apply_self, Finsupp.fst_sumFinsuppEquivProdFinsupp]
        rfl
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp), ← Finsupp.snd_sumFinsuppEquivProdFinsupp,
          h, Finsupp.zero_apply]
    rw [if_pos h]
    conv_rhs => rw [hm]
    rw [MvPowerSeries.coeff_embDomain_rename]
  · rw [if_neg h, map_zero, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨y, rfl⟩
    apply h
    ext z
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    rfl

private theorem dropMu_flat_X (v : τ) :
    solveCoreFlat ρ τ κ (MvPowerSeries.X v) = MvPowerSeries.X (Sum.inr v) := by
  ext m
  rw [solveCoreFlat_coeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  by_cases h : m = Finsupp.single (Sum.inr v) 1
  · subst h
    have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.single (Sum.inr v) 1 : ρ ⊕ τ →₀ ℕ)).2 = Finsupp.single v 1 := by
      ext y
      rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.single_apply, Finsupp.single_apply]
      simp
    have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.single (Sum.inr v) 1 : ρ ⊕ τ →₀ ℕ)).1 = 0 := by
      ext y
      rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.single_apply]
      simp
    rw [if_pos h1, if_pos rfl, h2, MvPowerSeries.coeff_one, if_pos rfl]
  · rw [if_neg h]
    split_ifs with h1
    · rw [MvPowerSeries.coeff_one, if_neg]
      intro h2
      apply h
      ext z
      rcases z with y | y
      · rw [← Finsupp.fst_sumFinsuppEquivProdFinsupp, h2, Finsupp.single_apply]
        simp
      · rw [← Finsupp.snd_sumFinsuppEquivProdFinsupp, h1, Finsupp.single_apply, Finsupp.single_apply]
        simp
    · rw [map_zero]

end Nd3Flat

section Nd3Equiv

private def dropMuεf {a f s : ℕ} (nE : Fin s → ℕ) :
    (Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ (Fin a ⊕ {j : Fin s // 0 < nE j}) →
      Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0}
  | Sum.inl (Sum.inl i) => Sum.inl (Fin.natAdd a i)
  | Sum.inl (Sum.inr j) => Sum.inr ⟨j.1.succ, Fin.succ_ne_zero _⟩
  | Sum.inr (Sum.inl j) => Sum.inl (Fin.castAdd f j)
  | Sum.inr (Sum.inr j) => Sum.inr ⟨j.1.succ, Fin.succ_ne_zero _⟩

private theorem dropMuεf_bijective {a f s : ℕ} (nE : Fin s → ℕ) :
    Function.Bijective (dropMuεf (a := a) (f := f) nE) := by
  have hsurj : Function.Surjective (dropMuεf (a := a) (f := f) nE) := by
    rintro (i | ⟨k, hk⟩)
    · refine Fin.addCases (motive := fun i => ∃ z, dropMuεf (a := a) (f := f) nE z = Sum.inl i)
        (fun j => ⟨Sum.inr (Sum.inl j), rfl⟩) (fun j => ⟨Sum.inl (Sum.inl j), rfl⟩) i
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
      by_cases h : nE j = 0
      · exact ⟨Sum.inl (Sum.inr ⟨j, h⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨j, Nat.pos_of_ne_zero h⟩), rfl⟩
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, ?_⟩
  have h1 : Fintype.card {j : Fin s // 0 < nE j} = Fintype.card {j : Fin s // ¬ nE j = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun j => Nat.pos_iff_ne_zero)
  have h2 := Fintype.card_subtype_compl (fun j : Fin s => nE j = 0)
  have h3 := Fintype.card_subtype_le (fun j : Fin s => nE j = 0)
  have h4 : Fintype.card {k : Fin (s + 1) // k ≠ 0} = s := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simp
  simp only [Fintype.card_sum, Fintype.card_fin, h1, h2, h4, Fintype.card_fin] at *
  omega

end Nd3Equiv

section Nd3Base

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ N₀ : ℕ} {u : Fin f → D}

private theorem dropMu_ker_eq (hC : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    RingHom.ker (algebraMap D (logGr x Y e N nY nE)) =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) :=
  logConeKer_eq hC

private theorem dropMu_base_max (hC : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (logConeBase x Y e N nY nE)] :
    Ideal.span (Set.range fun z : Fin f ⊕ {j : Fin s // nE j = 0} =>
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (Sum.elim u (fun j => e j.1) z)) = maximalIdeal (logConeBase x Y e N nY nE) := by
  have hK := dropMu_ker_eq hC
  set K := RingHom.ker (algebraMap D (logGr x Y e N nY nE)) with hKdef
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective,
    ← hC.preLift.1, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    rcases z with k | ⟨j, hj⟩
    · exact Ideal.subset_span ⟨u k, Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩
    · exact Ideal.subset_span ⟨e j, Or.inr ⟨j, rfl⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have hzero : ∀ z ∈ K, Ideal.Quotient.mk K z ∈ Ideal.span (Set.range fun z :
        Fin f ⊕ {j : Fin s // nE j = 0} => Ideal.Quotient.mk K (Sum.elim u (fun j => e j.1) z)) := by
      intro z hz
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz]
      exact zero_mem _
    rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
    · exact hzero _ (by rw [hK]; exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact hzero _ (by rw [hK]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact Ideal.subset_span ⟨Sum.inl k, rfl⟩
    · by_cases hj : nE j = 0
      · exact Ideal.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
      · exact hzero _ (by rw [hK]; exact Ideal.subset_span (Or.inr ⟨j, Nat.pos_of_ne_zero hj, rfl⟩))

private theorem dropMu_base_dim (hC : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ringKrullDim (logConeBase x Y e N nY nE) =
      ((Fintype.card (Fin f ⊕ {j : Fin s // nE j = 0}) : ℕ) : WithBot ℕ∞) := by
  have hK := dropMu_ker_eq hC
  have h := (logConeNc_data_centre hC).2.2
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
  show ringKrullDim (D ⧸ RingHom.ker (algebraMap D (logGr x Y e N nY nE))) = _
  rw [hK]
  exact h

private theorem dropMu_base_p (hC : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ((ringChar (ResidueField D) : ℕ) : logConeBase x Y e N nY nE) = 0 := by
  have hK := dropMu_ker_eq hC
  rw [← map_natCast (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))),
    Ideal.Quotient.eq_zero_iff_mem, hK]
  rcases hC.allowed with ⟨j, hj⟩ | h
  · rcases hC.germ.vertical with h0 | ⟨_, hp⟩
    · rw [h0]
      exact zero_mem _
    · have hej : e j ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) :=
        Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
      exact (Ideal.span_singleton_le_iff_mem _).2 hej (hp j)
  · rw [h]
    exact zero_mem _

private theorem dropMu_base_isDomain (hC : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    IsDomain (logConeBase x Y e N nY nE) := by
  obtain ⟨-, κ, _, ⟨φ⟩⟩ := logConeBase_equiv hC
  exact Function.Injective.isDomain φ.toRingHom φ.injective

private theorem dropMu_exists_const (b : logVertexAlgebra x Y e N nY nE) :
    ∃ c : D, b - algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈ logVertexIdeal x Y e N nY nE := by
  obtain ⟨b, hb⟩ := b
  induction hb using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    apply Ideal.mem_sup_right
    apply Ideal.subset_span
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    convert zero_mem (logVertexIdeal x Y e N nY nE) using 1
    exact sub_eq_zero.2 (Subtype.ext rfl)
  | add f g hf hg ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨c', hc'⟩ := ihg
    refine ⟨c + c', ?_⟩
    have : (⟨f + g, add_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) -
        algebraMap D _ (c + c') = (⟨f, hf⟩ - algebraMap D _ c) + (⟨g, hg⟩ - algebraMap D _ c') := by
      rw [map_add]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add]
      ring
    rw [this]
    exact Ideal.add_mem _ hc hc'
  | mul f g hf hg ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨c', hc'⟩ := ihg
    refine ⟨c * c', ?_⟩
    have : (⟨f * g, mul_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) -
        algebraMap D _ (c * c') = (⟨f, hf⟩ - algebraMap D _ c) * ⟨g, hg⟩ +
          algebraMap D _ c * (⟨g, hg⟩ - algebraMap D _ c') := by
      rw [map_mul]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul]
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hc')

private theorem dropMu_range_append {β : Type*} {k l : ℕ} (p : Fin k → β) (q : Fin l → β) :
    Set.range (Fin.append p q) = Set.range p ∪ Set.range q := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (motive := fun i => Fin.append p q i ∈ Set.range p ∪ Set.range q)
      (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact Or.inl ⟨j, rfl⟩
    · rw [Fin.append_right]
      exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd l j, Fin.append_left p q j⟩
    · exact ⟨Fin.natAdd k j, Fin.append_right p q j⟩

end Nd3Base

section Nd3Defs

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) [(logVertexIdeal x Y e N nY nE).IsPrime]

private abbrev dropMuQ : Type u :=
  logDropRing x Y e N nY nE ⧸
    Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0}

private def dropMuιD : logVertexAlgebra x Y e N nY nE →+* logDropRing x Y e N nY nE :=
  (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE)).comp
    (algebraMap (logVertexAlgebra x Y e N nY nE) (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))

private def dropMumkQ : logDropRing x Y e N nY nE →+* dropMuQ x Y e N nY nE :=
  Ideal.Quotient.mk _

private theorem dropMu_fam0 :
    logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0 =
      dropMuιD x Y e N nY nE (logVertexT x Y e N nY nE) := rfl

private theorem dropMu_famS (j : Fin s) :
    logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) j.succ =
      dropMuιD x Y e N nY nE (logVertexE x Y e N nY nE j) := rfl

private theorem dropMu_mkQ_T :
    dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE (logVertexT x Y e N nY nE)) = 0 := by
  rw [dropMumkQ, Ideal.Quotient.eq_zero_iff_mem, ← dropMu_fam0]
  exact Ideal.mem_span_singleton_self _

private def dropMuιG : logGr x Y e N nY nE →+* dropMuQ x Y e N nY nE :=
  Ideal.Quotient.lift _ ((dropMumkQ x Y e N nY nE).comp (dropMuιD x Y e N nY nE)) (by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [RingHom.comp_apply, map_mul, map_mul, dropMu_mkQ_T, mul_zero])

private theorem dropMu_ιG_mk (b : logVertexAlgebra x Y e N nY nE) :
    dropMuιG x Y e N nY nE (Ideal.Quotient.mk _ b) =
      dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE b) := rfl

private def dropMuιAQ : logConeBase x Y e N nY nE →+* dropMuQ x Y e N nY nE :=
  (dropMuιG x Y e N nY nE).comp (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)))

private theorem dropMu_ιAQ_mk (c : D) :
    dropMuιAQ x Y e N nY nE (Ideal.Quotient.mk _ c) =
      dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE
        (algebraMap D (logVertexAlgebra x Y e N nY nE) c)) := rfl

private def dropMuyS (u : Fin f → D) :
    Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0} → dropMuQ x Y e N nY nE :=
  Sum.elim (fun i => dropMumkQ x Y e N nY nE
      (Fin.append (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) i))
    (fun k => dropMumkQ x Y e N nY nE
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) k.1))

end Nd3Defs

section Nd3Chi

variable {D : Type u} [CommRing D] {s m a f : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) [IsLocalRing (logConeBase x Y e N nY nE)]

private def dropMuχ
    (θ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) (ResidueField (logConeBase x Y e N nY nE))
      →+* logConeBase x Y e N nY nE) (hθ : Function.Bijective θ) :
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+*
      MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) :=
  (MvPowerSeries.renameEquiv _ (Equiv.ofBijective _
      (dropMuεf_bijective (a := a) (f := f) nE))).toRingEquiv.toRingHom.comp
    ((solveCoreFlat (Fin f ⊕ {j : Fin s // nE j = 0}) (LogConeVar a nE) _).toRingHom.comp
      ((MvPolynomial.coeToMvPowerSeries.ringHom).comp
        (MvPolynomial.map (RingEquiv.ofBijective θ hθ).symm.toRingHom)))

variable (θ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) (ResidueField (logConeBase x Y e N nY nE))
      →+* logConeBase x Y e N nY nE) (hθ : Function.Bijective θ)

private theorem dropMuχ_injective : Function.Injective (dropMuχ x Y e N nY nE θ hθ) := by
  have h1 : Function.Injective (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (LogConeVar a nE) (MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0})
        (ResidueField (logConeBase x Y e N nY nE))) →+* _) := MvPolynomial.coe_injective _ _
  exact (MvPowerSeries.renameEquiv _ _).injective.comp ((solveCoreFlat _ _ _).injective.comp
    (h1.comp (MvPolynomial.map_injective _ (RingEquiv.ofBijective θ hθ).symm.injective)))

private theorem dropMuχ_X (v : LogConeVar a nE) :
    dropMuχ x Y e N nY nE θ hθ (MvPolynomial.X v) =
      MvPowerSeries.X (dropMuεf (a := a) (f := f) nE (Sum.inr v)) := by
  simp only [dropMuχ, RingHom.comp_apply, MvPolynomial.map_X,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  show MvPowerSeries.rename _ (solveCoreFlat _ _ _ (MvPowerSeries.X v)) = _
  rw [dropMu_flat_X, MvPowerSeries.rename_X]
  rfl

private theorem dropMuχ_C (b : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0})
    (ResidueField (logConeBase x Y e N nY nE))) :
    dropMuχ x Y e N nY nE θ hθ (MvPolynomial.C (θ b)) =
      MvPowerSeries.rename (Equiv.ofBijective _ (dropMuεf_bijective (a := a) (f := f) nE))
        (MvPowerSeries.rename (Function.Embedding.inl :
          (Fin f ⊕ {j : Fin s // nE j = 0}) ↪ _ ⊕ LogConeVar a nE) b) := by
  simp only [dropMuχ, RingHom.comp_apply, MvPolynomial.map_C,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
  rw [show (RingEquiv.ofBijective θ hθ).symm.toRingHom (θ b) = b from
    (RingEquiv.ofBijective θ hθ).symm_apply_apply b]
  show MvPowerSeries.rename _ (solveCoreFlat _ _ _ (MvPowerSeries.C b)) = _
  rw [dropMu_flat_C]

end Nd3Chi

section Nd3Main

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}
  [(logVertexIdeal x Y e N nY nE).IsPrime]
  [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]

private theorem dropMu_yS_mem
    (hL' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w)
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [IsLocalRing (dropMuQ x Y e N nY nE)] (q : Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0}) :
    dropMuyS x Y e N nY nE u q ∈ maximalIdeal (dropMuQ x Y e N nY nE) := by
  have hmQ : (maximalIdeal (logDropRing x Y e N nY nE)).map (dropMumkQ x Y e N nY nE) =
      maximalIdeal (dropMuQ x Y e N nY nE) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmDo : ∀ z ∈ Set.range (logDropX x Y e N nY nE) ∪ Set.range (logDropY x Y e N nY nE) ∪
      Set.range (logDropU x Y e N nY nE u) ∪
        Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)),
      z ∈ maximalIdeal (logDropRing x Y e N nY nE) := fun z hz => hL'.1 ▸ Ideal.subset_span hz
  rw [← hmQ]
  rcases q with i | ⟨k, hk⟩
  · show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
      (logDropU x Y e N nY nE u) i) ∈ _
    apply Ideal.mem_map_of_mem
    refine Fin.addCases (motive := fun i => Fin.append (logDropY x Y e N nY nE)
      (logDropU x Y e N nY nE u) i ∈ maximalIdeal _) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hmDo _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hmDo _ (Or.inl (Or.inr ⟨j, rfl⟩))
  · exact Ideal.mem_map_of_mem _ (hG.mem_maximalIdeal k)

private theorem dropMu_compat
    (hL' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w)
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [IsLocalRing (dropMuQ x Y e N nY nE)] [IsLocalRing (logConeBase x Y e N nY nE)]
    [IsAdicComplete (maximalIdeal (dropMuQ x Y e N nY nE)) (dropMuQ x Y e N nY nE)]
    (ιA : ResidueField (logConeBase x Y e N nY nE) →+* logConeBase x Y e N nY nE)
    (θ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) (ResidueField (logConeBase x Y e N nY nE))
      →+* logConeBase x Y e N nY nE) (hθbij : Function.Bijective θ)
    (hθC : θ.comp MvPowerSeries.C = ιA)
    (hθX : ∀ z, θ (MvPowerSeries.X z) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (Sum.elim u (fun j => e j.1) z))
    (hθm : ∀ n : ℕ, Ideal.map θ (seriesMaximalIdeal _ _ ^ n) ≤
      maximalIdeal (logConeBase x Y e N nY nE) ^ n)
    (hAm : Ideal.span (Set.range fun z : Fin f ⊕ {j : Fin s // nE j = 0} =>
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (Sum.elim u (fun j => e j.1) z)) = maximalIdeal (logConeBase x Y e N nY nE))
    (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)) →+* dropMuQ x Y e N nY nE)
    (hψC : ψ.comp MvPowerSeries.C = (dropMuιAQ x Y e N nY nE).comp ιA)
    (hψX : ∀ q, ψ (MvPowerSeries.X q) = dropMuyS x Y e N nY nE u q)
    (hψm : ∀ n : ℕ, Ideal.map ψ (seriesMaximalIdeal _ _ ^ n) ≤
      maximalIdeal (dropMuQ x Y e N nY nE) ^ n) :
    ψ.comp (dropMuχ x Y e N nY nE θ hθbij) =
      (dropMuιG x Y e N nY nE).comp (logConeMap x Y e N nY nE) := by
  set ε := Equiv.ofBijective _ (dropMuεf_bijective (a := a) (f := f) nE) with hε
  have hyA : ∀ z, dropMuιAQ x Y e N nY nE (Ideal.Quotient.mk _ (Sum.elim u (fun j => e j.1) z)) =
      dropMuyS x Y e N nY nE u (dropMuεf (a := a) (f := f) nE (Sum.inl z)) := by
    rintro (k | ⟨j, hj⟩)
    · rw [dropMu_ιAQ_mk]
      show _ = dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
        (logDropU x Y e N nY nE u) (Fin.natAdd a k))
      rw [Fin.append_right]
      rfl
    · rw [dropMu_ιAQ_mk]
      show _ = dropMumkQ x Y e N nY nE
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) j.succ)
      rw [dropMu_famS]
      simp only [Sum.elim_inr]
      rw [dropMu_algE, hj, pow_zero, mul_one]
  have hyAm : ∀ z : Fin f ⊕ {j : Fin s // nE j = 0},
      dropMuιAQ x Y e N nY nE (Ideal.Quotient.mk _ (Sum.elim u (fun j => e j.1) z)) ∈
      maximalIdeal (dropMuQ x Y e N nY nE) := fun z => by
    rw [hyA]
    exact dropMu_yS_mem hL' hG _
  have hAQm : (maximalIdeal (logConeBase x Y e N nY nE)).map (dropMuιAQ x Y e N nY nE) ≤
      maximalIdeal (dropMuQ x Y e N nY nE) := by
    rw [← hAm, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact hyAm z
  have key : ψ.comp ((MvPowerSeries.rename ε).toRingHom.comp
      (MvPowerSeries.rename (Function.Embedding.inl :
        (Fin f ⊕ {j : Fin s // nE j = 0}) ↪ _ ⊕ LogConeVar a nE)).toRingHom) =
      (dropMuιAQ x Y e N nY nE).comp θ := by
    refine (substitution_existsUnique ((dropMuιAQ x Y e N nY nE).comp ιA)
      (maximalIdeal (dropMuQ x Y e N nY nE)) _ hyAm).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.rename_C]
      exact RingHom.congr_fun hψC c
    · intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.rename_X]
      rw [hψX, hyA]
      rfl
    · intro n
      rw [← Ideal.map_map]
      refine le_trans (Ideal.map_mono ?_) (hψm n)
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) n
      rw [Ideal.mem_comap, mem_seriesMaximalIdeal]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.constantCoeff_rename]
      exact mem_seriesMaximalIdeal.1 hb
    · rw [RingHom.comp_assoc, hθC]
    · intro z
      rw [RingHom.comp_apply, hθX]
    · intro n
      rw [← Ideal.map_map]
      refine le_trans (Ideal.map_mono (hθm n)) ?_
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hAQm n
  apply MvPolynomial.ringHom_ext
  · intro c
    obtain ⟨b, rfl⟩ := hθbij.2 c
    rw [RingHom.comp_apply, dropMuχ_C, RingHom.comp_apply]
    have h := RingHom.congr_fun key b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, logConeMap, MvPolynomial.eval₂Hom_C]
    rfl
  · intro v
    rw [RingHom.comp_apply, dropMuχ_X, hψX, RingHom.comp_apply, logConeMap,
      MvPolynomial.eval₂Hom_X']
    rcases v with j | ⟨j, hj⟩
    · show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
        (logDropU x Y e N nY nE u) (Fin.castAdd f j)) = _
      rw [Fin.append_left]
      rfl
    · rfl

end Nd3Main

section Nd3Main2

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}
  [(logVertexIdeal x Y e N nY nE).IsPrime]
  [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]

private theorem dropMu_trunc [IsLocalRing (logConeBase x Y e N nY nE)]
    (θ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) (ResidueField (logConeBase x Y e N nY nE))
      →+* logConeBase x Y e N nY nE) (hθbij : Function.Bijective θ) (n : ℕ)
    (z : MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE))) :
    ∃ r, z - dropMuχ x Y e N nY nE θ hθbij r ∈
      AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) ^ n := by
  have hrange : ∀ P : MvPolynomial (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)),
      (P : MvPowerSeries _ _) ∈ (dropMuχ x Y e N nY nE θ hθbij).range := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C (θ (MvPowerSeries.C c)), ?_⟩
      rw [dropMuχ_C, MvPowerSeries.rename_C, MvPowerSeries.rename_C, MvPolynomial.coe_C]
    | add p q hp hq =>
      rw [MvPolynomial.coe_add]
      exact add_mem hp hq
    | mul_X p q hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
      refine mul_mem hp ?_
      obtain ⟨w', rfl⟩ := (dropMuεf_bijective (a := a) (f := f) nE).2 q
      rcases w' with zA | v
      · refine ⟨MvPolynomial.C (θ (MvPowerSeries.X zA)), ?_⟩
        rw [dropMuχ_C, MvPowerSeries.rename_X, MvPowerSeries.rename_X]
        rfl
      · exact ⟨MvPolynomial.X v, dropMuχ_X x Y e N nY nE θ hθbij v⟩
  obtain ⟨r, hr⟩ := hrange (MvPowerSeries.truncTotal n z)
  exact ⟨r, by rw [hr]; exact AdicSubst.sub_truncTotal_mem n z⟩

private theorem dropMu_approx (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (hL' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w)
    [hVmax : (logVertexIdeal x Y e N nY nE).IsMaximal]
    [IsNoetherianRing (logDropRing x Y e N nY nE)]
    [IsLocalRing (dropMuQ x Y e N nY nE)] [IsLocalRing (logConeBase x Y e N nY nE)]
    (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)) →+* dropMuQ x Y e N nY nE)
    (hψX : ∀ q, ψ (MvPowerSeries.X q) = dropMuyS x Y e N nY nE u q)
    (q : dropMuQ x Y e N nY nE) :
    ∃ gg : logGr x Y e N nY nE, q - dropMuιG x Y e N nY nE gg ∈
      (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE))).map ψ := by
  have hC := dropMu_coneData hS
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  set yS := dropMuyS x Y e N nY nE u with hyS
  have hmap : (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE))).map ψ = Ideal.span (Set.range yS) := by
    rw [AdicSubst.varIdeal, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext q
    exact hψX q
  have hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ))
      ((N : ℕ) : ℝ) := fun i => by
    have h := hC.mem i
    rwa [dropMu_append_weights] at h
  have hW : (dropMuW x Y e N nY nE).map
      ((dropMumkQ x Y e N nY nE).comp (dropMuιD x Y e N nY nE)) ≤
      Ideal.span (Set.range yS) := by
    rw [dropMuW, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ((hz | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [RingHom.comp_apply, dropMu_mkQ_T]
      exact zero_mem _
    · refine Ideal.subset_span ⟨Sum.inl (Fin.castAdd f j), ?_⟩
      show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
        (logDropU x Y e N nY nE u) (Fin.castAdd f j)) = _
      rw [Fin.append_left]
      rfl
    · exact Ideal.subset_span ⟨Sum.inr ⟨j.succ, Fin.succ_ne_zero j⟩, rfl⟩
  have hrad : maximalIdeal (dropMuQ x Y e N nY nE) ≤ (Ideal.span (Set.range yS)).radical := by
    rw [← map_maximalIdeal_of_surjective (dropMumkQ x Y e N nY nE) Ideal.Quotient.mk_surjective,
      ← hL'.1, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · have hxr := dropMu_X_mem_radical x Y e N nY nE hS.N_pos hx i
      have h1 := Ideal.map_radical_le ((dropMumkQ x Y e N nY nE).comp
        (dropMuιD x Y e N nY nE)) (I := dropMuW x Y e N nY nE)
      exact Ideal.radical_mono hW (h1 (Ideal.mem_map_of_mem _ hxr))
    · refine Ideal.le_radical (Ideal.subset_span ⟨Sum.inl (Fin.castAdd f j), ?_⟩)
      show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
        (logDropU x Y e N nY nE u) (Fin.castAdd f j)) = _
      rw [Fin.append_left]
    · refine Ideal.le_radical (Ideal.subset_span ⟨Sum.inl (Fin.natAdd a k), ?_⟩)
      show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
        (logDropU x Y e N nY nE u) (Fin.natAdd a k)) = _
      rw [Fin.append_right]
    · refine Fin.cases ?_ (fun j => ?_) k
      · show dropMumkQ x Y e N nY nE
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0) ∈ _
        have h0 : dropMumkQ x Y e N nY nE
            (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0) = 0 := by
          rw [dropMumkQ, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton_self _
        rw [h0]
        exact zero_mem _
      · exact Ideal.le_radical (Ideal.subset_span ⟨Sum.inr ⟨j.succ, Fin.succ_ne_zero j⟩, rfl⟩)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨zz, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨b, hb⟩ := dropApprox_exists_sub_mem (logVertexIdeal x Y e N nY nE) zz c
  refine ⟨Ideal.Quotient.mk _ b, ?_⟩
  rw [hmap, dropMu_ιG_mk]
  apply hc
  rw [← map_maximalIdeal_of_surjective (dropMumkQ x Y e N nY nE) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow]
  have : Ideal.Quotient.mk _ zz - dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE b) =
      dropMumkQ x Y e N nY nE (zz - dropMuιD x Y e N nY nE b) :=
    ((dropMumkQ x Y e N nY nE).map_sub _ _).symm
  rw [this]
  exact Ideal.mem_map_of_mem _ hb

end Nd3Main2

section Nd3Main3

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}
  [(logVertexIdeal x Y e N nY nE).IsPrime]
  [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]

set_option maxHeartbeats 1000000 in

private theorem dropMu_faith (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [hVmax : (logVertexIdeal x Y e N nY nE).IsMaximal]
    [IsLocalRing (dropMuQ x Y e N nY nE)] [IsLocalRing (logConeBase x Y e N nY nE)]
    (θ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) (ResidueField (logConeBase x Y e N nY nE))
      →+* logConeBase x Y e N nY nE) (hθbij : Function.Bijective θ)
    (hθX : ∀ z, θ (MvPowerSeries.X z) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (Sum.elim u (fun j => e j.1) z))
    (ψ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)) →+* dropMuQ x Y e N nY nE)
    (hcomm : ψ.comp (dropMuχ x Y e N nY nE θ hθbij) =
      (dropMuιG x Y e N nY nE).comp (logConeMap x Y e N nY nE))
    (n : ℕ) (gg : logGr x Y e N nY nE)
    (hgg : dropMuιG x Y e N nY nE gg ∈ (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) ^ n).map ψ) :
    gg ∈ ((AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) ^ n).comap
          (dropMuχ x Y e N nY nE θ hθbij)).map (logConeMap x Y e N nY nE) := by
  have hC := dropMu_coneData hS
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top, Ideal.comap_top, Ideal.map_top]
    exact Submodule.mem_top
  have hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ))
      ((N : ℕ) : ℝ) := fun i => by
    have h := hC.mem i
    rwa [dropMu_append_weights] at h
  let yR : (Fin f ⊕ {j : Fin s // nE j = 0}) ⊕ LogConeVar a nE →
      MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) :=
    Sum.elim (fun z => MvPolynomial.C (θ (MvPowerSeries.X z))) (fun v => MvPolynomial.X v)
  have hχyR : ∀ w', dropMuχ x Y e N nY nE θ hθbij (yR w') =
      MvPowerSeries.X (dropMuεf (a := a) (f := f) nE w') := by
    rintro (z | v)
    · show dropMuχ x Y e N nY nE θ hθbij (MvPolynomial.C (θ (MvPowerSeries.X z))) = _
      rw [dropMuχ_C, MvPowerSeries.rename_X, MvPowerSeries.rename_X]
      rfl
    · exact dropMuχ_X x Y e N nY nE θ hθbij v
  have hvar : AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)) =
        (Ideal.span (Set.range yR)).map (dropMuχ x Y e N nY nE θ hθbij) := by
    rw [AdicSubst.varIdeal, Ideal.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨w', rfl⟩ := (dropMuεf_bijective (a := a) (f := f) nE).2 q
      exact ⟨yR w', ⟨w', rfl⟩, hχyR w'⟩
    · rintro ⟨_, ⟨w', rfl⟩, rfl⟩
      exact ⟨_, (hχyR w').symm⟩
  have hIRn : Ideal.span (Set.range yR) ^ n ≤
      (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) ^ n).comap (dropMuχ x Y e N nY nE θ hθbij) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hvar]
  suffices h : gg ∈ (Ideal.span (Set.range yR) ^ n).map (logConeMap x Y e N nY nE) from
    Ideal.map_mono hIRn h
  have hIGn : ((Ideal.span (Set.range yR)).map (logConeMap x Y e N nY nE) ^ n).map
      (dropMuιG x Y e N nY nE) = (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE)) ^ n).map ψ := by
    rw [← Ideal.map_pow, Ideal.map_map, ← hcomm, ← Ideal.map_map, Ideal.map_pow, ← hvar]
  set IG := (Ideal.span (Set.range yR)).map (logConeMap x Y e N nY nE) with hIG
  have hgg' : dropMuιG x Y e N nY nE gg ∈ (IG ^ n).map (dropMuιG x Y e N nY nE) := by
    rw [hIGn]
    exact hgg
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective gg
  set 𝔞 := (IG ^ n).comap (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) with h𝔞
  have hT𝔞 : logVertexT x Y e N nY nE ∈ 𝔞 := by
    rw [h𝔞, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact zero_mem _
  have hin : ∀ z, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) z ∈ IG →
      z ∈ 𝔞.radical := fun z hz =>
    ⟨n, by rw [h𝔞, Ideal.mem_comap, map_pow]; exact Ideal.pow_mem_pow hz n⟩
  have hφX : ∀ v, logConeMap x Y e N nY nE (MvPolynomial.X v) ∈ IG :=
    fun v => Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Sum.inr v, rfl⟩)
  have hφC : ∀ z, logConeMap x Y e N nY nE (MvPolynomial.C (θ (MvPowerSeries.X z))) ∈ IG :=
    fun z => Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Sum.inl z, rfl⟩)
  have hYr : ∀ j, logVertexY x Y e N nY nE j ∈ 𝔞.radical := fun j => hin _ (by
    have h := hφX (Sum.inl j)
    rw [logConeMap, MvPolynomial.eval₂Hom_X'] at h
    exact h)
  have hEr : ∀ j, 0 < nE j → logVertexE x Y e N nY nE j ∈ 𝔞.radical := fun j hj => hin _ (by
    have h := hφX (Sum.inr ⟨j, hj⟩)
    rw [logConeMap, MvPolynomial.eval₂Hom_X'] at h
    exact h)
  have hAr : ∀ z : Fin f ⊕ {j : Fin s // nE j = 0},
      algebraMap D (logVertexAlgebra x Y e N nY nE) (Sum.elim u (fun j => e j.1) z) ∈
      𝔞.radical := fun z => hin _ (by
    have h := hφC z
    rw [logConeMap, MvPolynomial.eval₂Hom_C, hθX, RingHom.kerLift_mk] at h
    exact h)
  have hEall : ∀ j, logVertexE x Y e N nY nE j ∈ 𝔞.radical := by
    intro j
    by_cases hj : nE j = 0
    · have h := hAr (Sum.inr ⟨j, hj⟩)
      simp only [Sum.elim_inr] at h
      rwa [dropMu_algE, hj, pow_zero, mul_one] at h
    · exact hEr j (Nat.pos_of_ne_zero hj)
  have hW : dropMuW x Y e N nY nE ≤ 𝔞.radical := by
    rw [dropMuW, Ideal.span_le]
    rintro _ ((hz | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Ideal.le_radical hT𝔞
    · exact hYr j
    · exact hEr j hj
  have hXr : ∀ i, logVertexX x Y e N nY nE i ∈ 𝔞.radical := fun i => by
    have h1 := dropMu_X_mem_radical x Y e N nY nE hS.N_pos hx i
    have h2 := Ideal.radical_mono hW h1
    rwa [Ideal.radical_idem] at h2
  have hV : logVertexIdeal x Y e N nY nE ≤ 𝔞.radical := by
    unfold logVertexIdeal
    refine sup_le ?_ ?_
    · rw [← hS.lift.1, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
      · rw [SetLike.mem_coe, dropMu_algX]
        exact Ideal.mul_mem_right _ _ (hXr i)
      · rw [SetLike.mem_coe, dropMu_algY]
        exact Ideal.mul_mem_right _ _ (hYr j)
      · exact hAr (Sum.inl k)
      · rw [SetLike.mem_coe, dropMu_algE]
        exact Ideal.mul_mem_right _ _ (hEall j)
    · rw [Ideal.span_le]
      rintro _ (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Ideal.le_radical hT𝔞
      · exact hXr i
      · exact hYr j
      · exact hEall j
  have hVfg : (logVertexIdeal x Y e N nY nE).FG := by
    unfold logVertexIdeal
    refine Submodule.FG.sup (Ideal.FG.map (IsNoetherian.noetherian _) _) (Submodule.fg_span ?_)
    exact (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hV hVfg
  have key := dropApprox_comap_map (logVertexIdeal x Y e N nY nE) 𝔞 hc
  have h1 : (IG ^ n).map (dropMuιG x Y e N nY nE) =
      (𝔞.map (dropMuιD x Y e N nY nE)).map (dropMumkQ x Y e N nY nE) := by
    have hsurj : IG ^ n = 𝔞.map (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    have hcompq : (dropMuιG x Y e N nY nE).comp
        (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) =
        (dropMumkQ x Y e N nY nE).comp (dropMuιD x Y e N nY nE) :=
      RingHom.ext fun b => dropMu_ιG_mk x Y e N nY nE b
    rw [hsurj, Ideal.map_map, hcompq, ← Ideal.map_map]
  rw [h1, dropMu_ιG_mk] at hgg'
  have h2 : dropMuιD x Y e N nY nE b ∈ 𝔞.map (dropMuιD x Y e N nY nE) := by
    rw [dropMumkQ, Ideal.mem_quotient_iff_mem_sup] at hgg'
    have hle : Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0} ≤
        𝔞.map (dropMuιD x Y e N nY nE) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, dropMu_fam0]
      exact Ideal.mem_map_of_mem _ hT𝔞
    rwa [sup_eq_left.2 hle] at hgg'
  have h3 : b ∈ 𝔞 := by
    rw [← key, Ideal.mem_comap]
    exact h2
  have h4 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈ IG ^ n := h3
  rwa [hIG, ← Ideal.map_pow] at h4

end Nd3Main3

section Nd3Final

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}
  [(logVertexIdeal x Y e N nY nE).IsPrime]
  [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]

private theorem dropMu_ιAQ_max
    (hL' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w)
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [IsLocalRing (dropMuQ x Y e N nY nE)] [IsLocalRing (logConeBase x Y e N nY nE)]
    (hAm : Ideal.span (Set.range fun z : Fin f ⊕ {j : Fin s // nE j = 0} =>
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (Sum.elim u (fun j => e j.1) z)) = maximalIdeal (logConeBase x Y e N nY nE))
    {z : logConeBase x Y e N nY nE} (hz : z ∈ maximalIdeal (logConeBase x Y e N nY nE)) :
    dropMuιAQ x Y e N nY nE z ∈ maximalIdeal (dropMuQ x Y e N nY nE) := by
  have hle : (maximalIdeal (logConeBase x Y e N nY nE)).map (dropMuιAQ x Y e N nY nE) ≤
      maximalIdeal (dropMuQ x Y e N nY nE) := by
    rw [← hAm, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨z', rfl⟩, rfl⟩
    rcases z' with k | ⟨j, hj⟩
    · have h := dropMu_yS_mem hL' hG (Sum.inl (Fin.natAdd a k))
      rw [SetLike.mem_coe, dropMu_ιAQ_mk]
      have e1 : dropMuyS x Y e N nY nE u (Sum.inl (Fin.natAdd a k)) =
          dropMumkQ x Y e N nY nE (logDropU x Y e N nY nE u k) := by
        show dropMumkQ x Y e N nY nE (Fin.append (logDropY x Y e N nY nE)
          (logDropU x Y e N nY nE u) (Fin.natAdd a k)) = _
        rw [Fin.append_right]
      rw [e1] at h
      exact h
    · have h := dropMu_yS_mem hL' hG (Sum.inr ⟨j.succ, Fin.succ_ne_zero j⟩)
      rw [SetLike.mem_coe, dropMu_ιAQ_mk]
      simp only [Sum.elim_inr]
      rw [dropMu_algE, hj, pow_zero, mul_one]
      exact h
  exact hle (Ideal.mem_map_of_mem _ hz)

set_option maxHeartbeats 2000000 in

theorem dropMu_mem_logMuRanks (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    (hL' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      (logDropX x Y e N nY nE) (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) w)
    (hdim : ringKrullDim (logDropRing x Y e N nY nE) = ringKrullDim D + 1) :
    logMu D e ∈ logMuRanks (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) := by
  classical
  have hC := dropMu_coneData hS
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  have := hS.germ.isAdicComplete
  have := hG.isNoetherianRing
  have := hG.isAdicComplete
  have hKtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ :=
    (logConeBase_equiv hC).1.ne_top
  have := sepFinite_quotient_isLocalRing _ hKtop
  have := sepFinite_quotient_isAdicComplete _ hKtop
  have := dropMu_base_isDomain hC
  have hpp : (ringChar (ResidueField D)).Prime := hS.germ.prime_residueChar
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hpp⟩
  have hpA := dropMu_base_p hC
  have : CharP (logConeBase x Y e N nY nE) (ringChar (ResidueField D)) :=
    (CharP.charP_iff_prime_eq_zero hpp).2 hpA
  have : CharP (ResidueField (logConeBase x Y e N nY nE)) (ringChar (ResidueField D)) :=
    (CharP.charP_iff_prime_eq_zero hpp).2 (by
      rw [← map_natCast (residue (logConeBase x Y e N nY nE)), hpA, map_zero])
  obtain ⟨ιA, hιA⟩ := exists_coefficientField (p := ringChar (ResidueField D))
    (D := logConeBase x Y e N nY nE)
  have hAm := dropMu_base_max hC
  obtain ⟨θ, hθC, hθX, hθbij, hθm⟩ := dropMu_cohenEquiv ιA hιA (dropMu_base_dim hC) _ hAm
  have hmD : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hS.lift.1 ▸ Ideal.subset_span hz
  have hVmax : (logVertexIdeal x Y e N nY nE).IsMaximal :=
    logVertexIdeal_isMaximal x Y e N nY nE (fun i => hmD _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      (fun j => hmD _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))) (fun j => hmD _ (Or.inr ⟨j, rfl⟩))
  have hJ0top : Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (hG.mem_maximalIdeal 0)))
  have : IsLocalRing (dropMuQ x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hJ0top
  have : IsAdicComplete (maximalIdeal (dropMuQ x Y e N nY nE)) (dropMuQ x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hJ0top
  obtain ⟨ψ, ⟨hψC, hψX, hψm⟩, -⟩ := substitution_existsUnique
    ((dropMuιAQ x Y e N nY nE).comp ιA) (maximalIdeal (dropMuQ x Y e N nY nE))
    (dropMuyS x Y e N nY nE u) (dropMu_yS_mem hL' hG)
  have hcomm := dropMu_compat hL' hG ιA θ hθbij hθC hθX hθm hAm ψ hψC hψX hψm
  have hIm : AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE)) ≤ maximalIdeal _ := by
    rw [AdicSubst.varIdeal, Ideal.span_le]
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, ← seriesMaximalIdeal_eq]
    exact X_mem_seriesMaximalIdeal q
  have hIQ : (AdicSubst.varIdeal (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
      (ResidueField (logConeBase x Y e N nY nE))).map ψ ≤
        maximalIdeal (dropMuQ x Y e N nY nE) := by
    rw [AdicSubst.varIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hψX]
    exact dropMu_yS_mem hL' hG q
  obtain ⟨hψfin, hrank⟩ := dropMu_rank_eq (dropMuχ x Y e N nY nE θ hθbij)
    (dropMuχ_injective x Y e N nY nE θ hθbij) (logConeMap x Y e N nY nE) (logConeMap_finite hC)
    ψ (dropMuιG x Y e N nY nE) hcomm _ (Submodule.fg_span (Set.finite_range _)) hIm hIQ
    (dropMu_approx hS hL' ψ hψX) (dropMu_trunc θ hθbij)
    (dropMu_faith hS θ hθbij hθX ψ hcomm)
  have hμ := logCone_rank hC
  have hmQ : (maximalIdeal (logDropRing x Y e N nY nE)).map
      (Ideal.Quotient.mk (Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0})) =
        maximalIdeal (dropMuQ x Y e N nY nE) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

  have hpos : 0 < (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) := by
    let _ := (logConeMap x Y e N nY nE).toModule
    have : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) := logConeMap_finite hC
    rw [Nat.pos_iff_ne_zero, Ne, genericRank_eq_zero_iff]
    rintro ⟨r, hr, h⟩
    apply hr
    apply logConeMap_injective hC
    have h1 : logConeMap x Y e N nY nE r * 1 = 0 := h 1
    rw [mul_one] at h1
    rw [map_zero]
    exact h1
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    let _ := ψ.toModule
    have : Module.Finite (MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE))) (dropMuQ x Y e N nY nE) := hψfin
    have h0 : genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE))) (dropMuQ x Y e N nY nE) = 0 :=
      genericRank_eq_zero_iff.2 ⟨z, hne, fun q => by
        show ψ z * q = 0
        rw [hz, zero_mul]⟩
    have h1 : (letI := ψ.toModule; genericRank (MvPowerSeries (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0})
        (ResidueField (logConeBase x Y e N nY nE))) (dropMuQ x Y e N nY nE)) = 0 := h0
    rw [hrank] at h1
    omega

  have hψC' : ∀ c, ψ (MvPowerSeries.C c) = dropMuιAQ x Y e N nY nE (ιA c) :=
    fun c => RingHom.congr_fun hψC c
  have hVm : ∀ v ∈ logVertexIdeal x Y e N nY nE,
      dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE v) ∈
        maximalIdeal (dropMuQ x Y e N nY nE) := by
    intro v hv
    have h1 : algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) v ∈
          maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hv
    have h2 : dropMuιD x Y e N nY nE v ∈ maximalIdeal (logDropRing x Y e N nY nE) := by
      have h3 := Ideal.mem_map_of_mem (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logDropRing x Y e N nY nE)) h1
      rwa [← AdicCompletion.maximalIdeal_eq_map] at h3
    rw [← hmQ]
    exact Ideal.mem_map_of_mem _ h2
  have hex : ∀ yq : dropMuQ x Y e N nY nE, ∃ c, yq - ψ (MvPowerSeries.C c) ∈
      maximalIdeal (dropMuQ x Y e N nY nE) := by
    intro yq
    obtain ⟨gg, hgg⟩ := dropMu_approx hS hL' ψ hψX yq
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective gg
    obtain ⟨d', hd'⟩ := dropMu_exists_const b
    refine ⟨residue (logConeBase x Y e N nY nE) (Ideal.Quotient.mk _ d'), ?_⟩
    have e1 : yq - ψ (MvPowerSeries.C (residue (logConeBase x Y e N nY nE) (Ideal.Quotient.mk _ d'))) =
        (yq - dropMuιG x Y e N nY nE (Ideal.Quotient.mk _ b)) +
          dropMumkQ x Y e N nY nE (dropMuιD x Y e N nY nE
            (b - algebraMap D (logVertexAlgebra x Y e N nY nE) d')) +
          dropMuιAQ x Y e N nY nE (Ideal.Quotient.mk _ d' -
            ιA (residue (logConeBase x Y e N nY nE) (Ideal.Quotient.mk _ d'))) := by
      rw [hψC', RingHom.map_sub, RingHom.map_sub, dropMu_ιG_mk, RingHom.map_sub, dropMu_ιAQ_mk]
      ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.add_mem _ (hIQ hgg) (hVm _ hd'))
      (dropMu_ιAQ_max hL' hG hAm ?_)
    rw [← residue_eq_zero_iff, RingHom.map_sub, hιA, sub_self]
  refine ⟨0, ResidueField (logConeBase x Y e N nY nE), inferInstance, a + f, ψ, ?_, hψinj, hψfin,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdim, hS.lift.2.1]
    exact_mod_cast (by omega : a + f + s + 1 = a + f + (s + 1))
  · intro yq
    rw [hmQ]
    obtain ⟨c0, hc0⟩ := hex yq
    refine ⟨c0, hc0, fun c' hc' => ?_⟩
    by_contra hne
    have hunit : IsUnit (MvPowerSeries.C (c0 - c') : MvPowerSeries
        (Fin (a + f) ⊕ {k : Fin (s + 1) // k ≠ 0}) (ResidueField (logConeBase x Y e N nY nE))) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
      exact (sub_ne_zero.2 (Ne.symm hne)).isUnit
    have hmem : ψ (MvPowerSeries.C (c0 - c')) ∈ maximalIdeal (dropMuQ x Y e N nY nE) := by
      have : ψ (MvPowerSeries.C (c0 - c')) = (yq - ψ (MvPowerSeries.C c')) -
          (yq - ψ (MvPowerSeries.C c0)) := by
        rw [map_sub, map_sub]
        ring
      rw [this]
      exact Ideal.sub_mem _ hc' hc0
    exact (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hunit.map ψ))
  · intro i
    rw [hψX, hmQ]
    exact dropMu_yS_mem hL' hG _
  · intro k
    exact hψX (Sum.inr k)
  · refine ⟨Fin.append (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u),
      fun i => (hψX (Sum.inl i)).symm, ?_⟩
    obtain ⟨M, hM⟩ := (IsLogGermLift.isLogPreLift g hG hL').2.2
    refine ⟨M, ?_⟩
    have hr : (Set.range fun i => logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
        (Fin.append (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) i)) =
        Set.range (fun j => logStratumMk (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) (logDropY x Y e N nY nE j)) ∪
        Set.range (fun k => logStratumMk (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
            (logDropU x Y e N nY nE u k)) := by
      rw [show (fun i => logStratumMk (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
          (Fin.append (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) i)) =
        logStratumMk (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) ∘
          Fin.append (logDropY x Y e N nY nE) (logDropU x Y e N nY nE u) from rfl,
        Set.range_comp, dropMu_range_append, Set.image_union, ← Set.range_comp,
        ← Set.range_comp]
      rfl
    rw [hM, hr]
  · exact (hrank.trans hμ).symm

end Nd3Final

end LargeCharacteristic.Mixed
