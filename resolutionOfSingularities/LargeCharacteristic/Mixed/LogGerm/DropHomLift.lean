import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone
import LargeCharacteristic.Mixed.LogGerm.CompareLevels
import LargeCharacteristic.Mixed.LogGerm.DropLevel

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropHomLiftPieces

variable {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logDropHomLift_grading_exists {k : ℕ} {z : logGrRed x Y e N nY nE}
    (hz : z ∈ logGrRedGrading x Y e N nY nE k) :
    ∃ (h : D) (b : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) h ∧
        z = logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨h, b, hb, rfl⟩ := hz
    exact ⟨h, b, hb, rfl⟩
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add z z' _ _ h1 h2 =>
    obtain ⟨h, b, hb, rfl⟩ := h1
    obtain ⟨h', b', hb', rfl⟩ := h2
    refine ⟨h + h', b + b', ?_, by rw [RingHom.map_add, RingHom.map_add]⟩
    rw [Subalgebra.coe_add, hb, hb', AddMonoidAlgebra.single_add]
  | smul r z _ ih =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨h, b, hb, rfl⟩ := ih
    refine ⟨d * h, d • b, ?_, ?_⟩
    · rw [Subalgebra.coe_smul, hb, AddMonoidAlgebra.smul_single, smul_eq_mul]
    · show algebraMap D (logGrRed x Y e N nY nE) d * _ = _
      rw [Algebra.smul_def, map_mul, map_mul]
      rfl

theorem logDropHomLift_E_mem_grading (j : Fin s) :
    logGrRedE x Y e N nY nE j ∈ logGrRedGrading x Y e N nY nE (nE j) :=
  Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩

theorem logDropHomLift_adjust {k : ℕ} {y : D} {b₀ : logVertexAlgebra x Y e N nY nE}
    (hb₀ : (b₀ : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y)
    {z : logGrRed x Y e N nY nE} (hz : z ∈ logGrRedGrading x Y e N nY nE k)
    (hze : z - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b₀) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE))) :
    ∃ (h : D) (b : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) h ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = z ∧
        h - y ∈ Ideal.span (Set.range e) := by
  have hb₀g : logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b₀) ∈ (logGrRedGrading x Y e N nY nE) k :=
    Submodule.subset_span ⟨y, b₀, hb₀, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hze
  have hpart : ∀ j, ∃ (g : D) (b : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) (g * e j) ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) =
          (DirectSum.decompose (logGrRedGrading x Y e N nY nE) (c j * logGrRedE x Y e N nY nE j) k : logGrRed x Y e N nY nE) := by
    intro j
    by_cases hj : nE j ≤ k
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le (logGrRedGrading x Y e N nY nE) (logDropHomLift_E_mem_grading j) hj]
      obtain ⟨g, b, hb, hbz⟩ := logDropHomLift_grading_exists
        (DirectSum.decompose (logGrRedGrading x Y e N nY nE) (c j) (k - nE j)).2
      refine ⟨g, b * logVertexE x Y e N nY nE j, ?_, ?_⟩
      · rw [Subalgebra.coe_mul, hb]
        show AddMonoidAlgebra.single _ g * AddMonoidAlgebra.single _ (e j) = _
        rw [AddMonoidAlgebra.single_mul_single]
        congr 1
        funext t
        simp only [Pi.add_apply]
        push_cast [Nat.cast_sub hj]
        ring
      · rw [map_mul, map_mul, ← hbz]
        rfl
    · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le (logGrRedGrading x Y e N nY nE) (logDropHomLift_E_mem_grading j) hj]
      exact ⟨0, 0, by simp, by simp⟩
  choose g b hb hbz using hpart
  refine ⟨y + ∑ j, g j * e j, b₀ + ∑ j, b j, ?_, ?_, ?_⟩
  · rw [Subalgebra.coe_add, hb₀, AddMonoidAlgebra.single_add]
    congr 1
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hb]
    have hs := map_sum (AddMonoidAlgebra.singleAddHom (R := D) (fun _ : Fin 1 => -(k : ℤ)))
      (fun j => g j * e j) Finset.univ
    simp only [AddMonoidAlgebra.singleAddHom_apply] at hs
    exact hs.symm
  · rw [RingHom.map_add, RingHom.map_add, RingHom.map_finsetSum, RingHom.map_finsetSum]
    simp only [hbz]
    have hsum : ∑ j, (DirectSum.decompose (logGrRedGrading x Y e N nY nE)
        (c j * logGrRedE x Y e N nY nE j) k : logGrRed x Y e N nY nE) =
        (DirectSum.decompose (logGrRedGrading x Y e N nY nE)
          (∑ j, c j * logGrRedE x Y e N nY nE j) k : logGrRed x Y e N nY nE) := by
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    have hself : (DirectSum.decompose (logGrRedGrading x Y e N nY nE)
        (z - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b₀)) k : logGrRed x Y e N nY nE) =
        z - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b₀) :=
      DirectSum.decompose_of_mem_same _ (Submodule.sub_mem _ hz hb₀g)
    rw [hsum, hc, hself]
    exact add_sub_cancel _ _
  · rw [add_sub_cancel_left]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

end DropHomLiftPieces

section DropHomLiftTransport

theorem logDropHomLift_level_map {R R' : Type*} [CommRing R] [CommRing R'] (Ψ : R ≃+* R') {n : ℕ}
    (z : Fin n → R) (ω : Fin n → ℝ) (c : ℝ) {y : R} (hy : y ∈ valuativeLevel z ω c) :
    Ψ y ∈ valuativeLevel (fun i => Ψ (z i)) ω c := by
  intro v hv h0 r hr hz
  have hsupp : (v.comap (Ψ : R →+* R')).supp = v.supp.comap (Ψ : R →+* R') :=
    Ideal.ext fun t => by
      simp only [AddValuation.mem_supp_iff, Ideal.mem_comap]
      rfl
  have hbot : (⊥ : Ideal R').comap (Ψ : R →+* R') = ⊥ := by
    ext t
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => Ψ.injective (by rw [map_zero]; exact h), fun h => by rw [h, map_zero]⟩
  have hmin : (v.comap (Ψ : R →+* R')).supp ∈ minimalPrimes R := by
    rw [hsupp]
    have h := Ideal.comap_minimalPrimes_eq_of_surjective (f := (Ψ : R →+* R')) Ψ.surjective ⊥
    rw [hbot] at h
    show _ ∈ (⊥ : Ideal R).minimalPrimes
    rw [h]
    exact ⟨v.supp, hv, rfl⟩
  exact hy (v.comap (Ψ : R →+* R')) hmin (fun t => h0 (Ψ t)) r hr hz

variable {D : Type u} [CommRing D] {s m a f : ℕ} {e : Fin s → D}

theorem logDropHomLift_span_le {x x₁ : Fin m → D} {Y Y₁ : Fin a → D} (u : Fin f → D)
    (hx : ∀ i, x₁ i - x i ∈ Ideal.span (Set.range e))
    (hY : ∀ j, Y₁ j - Y j ∈ Ideal.span (Set.range e)) :
    Ideal.span (Set.range x₁ ∪ Set.range Y₁ ∪ Set.range u ∪ Set.range e) ≤
      Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) := by
  have hE : Ideal.span (Set.range e) ≤
      Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) :=
    Ideal.span_mono fun t ht => Or.inr ht
  rw [Ideal.span_le]
  rintro t (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
  · rw [show x₁ i = x i + (x₁ i - x i) by ring]
    exact add_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) (hE (hx i))
  · rw [show Y₁ j = Y j + (Y₁ j - Y j) by ring]
    exact add_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))) (hE (hY j))
  · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

end DropHomLiftTransport

section DropHomLiftMain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem logDropHomLift_setting (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    {x₁ : Fin m → D} {Y₁ : Fin a → D}
    (hx₁ : ∀ i, x₁ i - x i ∈ Ideal.span (Set.range e))
    (hY₁ : ∀ j, Y₁ j - Y j ∈ Ideal.span (Set.range e))
    (hxV : ∀ i, (AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x₁ i) : Laurent D 1) ∈
      logVertexAlgebra x Y e N nY nE)
    (hYV : ∀ j, (AddMonoidAlgebra.single (fun _ => -(nY j : ℤ)) (Y₁ j) : Laurent D 1) ∈
      logVertexAlgebra x Y e N nY nE) :
    IsLogDropData (e := e) p₀ d g x₁ Y₁ u w N nY nE ∧
      logVertexAlgebra x Y e N nY nE = logVertexAlgebra x₁ Y₁ e N nY nE := by
  have hN := hS.N_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := hS.germ
  have hwN := hS.w_eq
  obtain ⟨hS0, -⟩ := logDropBridge_setting hS
  have hg : g.Good (ringChar (ResidueField D)) := hS.good _ hD.le_residueChar
  have hx1F : ∀ i, x₁ i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1 := by
    intro i
    have h := logCompareChange_coeff_mem x Y e w hN hwN (hxV i) (fun _ => -(N : ℤ))
    have e1 : (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x₁ i) : Laurent D 1).coeff
        (fun _ => -(N : ℤ)) = x₁ i := by
      simp [AddMonoidAlgebra.coeff_single]
    have e2 : (-(((fun _ : Fin 1 => -(N : ℤ)) 0 : ℤ) : ℝ) / N) = 1 := by
      push_cast
      field_simp
    rw [e1, e2] at h
    exact h
  have hY1F : ∀ j, Y₁ j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w j) := by
    intro j
    have h := logCompareChange_coeff_mem x Y e w hN hwN (hYV j) (fun _ => -(nY j : ℤ))
    have e1 : (AddMonoidAlgebra.single (fun _ : Fin 1 => -(nY j : ℤ)) (Y₁ j) : Laurent D 1).coeff
        (fun _ => -(nY j : ℤ)) = Y₁ j := by
      simp [AddMonoidAlgebra.coeff_single]
    have e2 : (-(((fun _ : Fin 1 => -(nY j : ℤ)) 0 : ℤ) : ℝ) / N) = (w j : ℝ) := by
      rw [hwN j]
      push_cast
      ring
    rw [e1, e2] at h
    exact h
  have hL1 : IsLogGermLift (e := e) g x₁ Y₁ u w := by
    obtain ⟨hspan, hdim, hw, hpsi, hstr⟩ := hS.lift
    refine ⟨?_, hdim, hw, hpsi, fun i => ?_⟩
    · rw [← hspan]
      refine le_antisymm (logDropHomLift_span_le u hx₁ hY₁)
        (logDropHomLift_span_le u (fun i => ?_) (fun j => ?_))
      · rw [← neg_sub]
        exact neg_mem (hx₁ i)
      · rw [← neg_sub]
        exact neg_mem (hY₁ j)
    · have hst : ∀ z z' : D, z - z' ∈ Ideal.span (Set.range e) →
          logStratumMk D e z = logStratumMk D e z' :=
        fun z z' h => Ideal.Quotient.eq.2 (Ideal.le_radical h)
      rw [hst _ _ (hx₁ i), show (fun j => logStratumMk D e (Y₁ j)) =
        fun j => logStratumMk D e (Y j) from funext fun j => hst _ _ (hY₁ j)]
      exact hstr i
  obtain ⟨hΩ1, -, hF⟩ := logCompare_change g hS0 rfl hg hL1 hx1F hY1F
  refine ⟨⟨hS.germ, hS.dim_le, hS.good, hL1, ?_, hS.allowed, hN, hwN, hS.ep_eq⟩, ?_⟩
  · have h : (fun j => (logEpStar D e g g j : ℝ)) = fun j => (nE j : ℝ) / N :=
      funext fun j => by rw [hS.ep_eq j]; push_cast; rfl
    rw [h]
    exact hΩ1
  · exact le_antisymm (compareLevels_vertex_le hN hwN hwN fun r => (hF r).ge)
      (compareLevels_vertex_le hN hwN hwN fun r => (hF r).le)

theorem logDropHomLift_lift (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (xc : Fin m → logGrRed x Y e N nY nE) (Yc : Fin a → logGrRed x Y e N nY nE)
    (hxc : ∀ i, xc i ∈ logGrRedGrading x Y e N nY nE N)
    (hYc : ∀ j, Yc j ∈ logGrRedGrading x Y e N nY nE (nY j))
    (hxe : ∀ i, xc i - logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)))
    (hYe : ∀ j, Yc j - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)))
    {ε' : Fin s → ℝ} (hε'0 : ∀ j, 0 ≤ ε' j)
    (hlev : ∀ i, logDropConeMk x Y e N nY nE (xc i) ∈
      valuativeLevel (Fin.append (fun j => logDropConeMk x Y e N nY nE (Yc j))
        (logDropConeE x Y e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1) :
    ∃ (x₁ : Fin m → D) (Y₁ : Fin a → D),
      IsLogConeSetting (e := e) g p₀ (d + 2) x₁ Y₁ u w N nY nE ∧
      IsDomain (logConeBase x₁ Y₁ e N nY nE) ∧
      ∀ i, logDropConeMk x₁ Y₁ e N nY nE
          (logGrRedMk x₁ Y₁ e N nY nE (logConeX x₁ Y₁ e N nY nE i)) ∈
        valuativeLevel (Fin.append (fun j => logDropConeMk x₁ Y₁ e N nY nE
            (logGrRedMk x₁ Y₁ e N nY nE (Ideal.Quotient.mk _ (logVertexY x₁ Y₁ e N nY nE j))))
          (logDropConeE x₁ Y₁ e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1 := by
  choose x₁ bx hbx hbxc hx1e using fun i =>
    logDropHomLift_adjust (b₀ := logVertexX x Y e N nY nE i) rfl (hxc i) (hxe i)
  choose Y₁ bY hbY hbYc hY1e using fun j =>
    logDropHomLift_adjust (b₀ := logVertexY x Y e N nY nE j) rfl (hYc j) (hYe j)
  obtain ⟨hS1, hV⟩ := logDropHomLift_setting hS hx1e hY1e
    (fun i => by rw [← hbx i]; exact (bx i).2) (fun j => by rw [← hbY j]; exact (bY j).2)
  obtain ⟨hS1c, hdom1⟩ := logDropBridge_setting hS1
  refine ⟨x₁, Y₁, hS1c, hdom1, fun i => ?_⟩
  obtain ⟨hS0, hdom0⟩ := logDropBridge_setting hS
  obtain ⟨φ, hφ⟩ := compareLevels_grRedEquiv hV
  have hφs : ∀ (b : logVertexAlgebra x₁ Y₁ e N nY nE) (b' : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = b' →
        φ.symm (logGrRedMk x₁ Y₁ e N nY nE (Ideal.Quotient.mk _ b)) =
          logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') := by
    intro b b' hbb
    rw [AlgEquiv.symm_apply_eq, hφ b' b hbb.symm]
  have hgr : ∀ k z, z ∈ logGrRedGrading x Y e N nY nE k →
      φ.toRingEquiv z ∈ logGrRedGrading x₁ Y₁ e N nY nE k :=
    fun k z hz => compareLevels_grRedEquiv_grading φ hφ hV.le k z hz
  have hgr' : ∀ k z, z ∈ logGrRedGrading x₁ Y₁ e N nY nE k →
      φ.toRingEquiv.symm z ∈ logGrRedGrading x Y e N nY nE k :=
    fun k z hz => compareLevels_grRedEquiv_grading φ.symm hφs hV.ge k z hz
  have hD := hS.germ
  have := hD.isNoetherianRing
  have := hdom0
  have := hdom1
  obtain ⟨hcd, -⟩ := logGrRed_isConeCompletionData hS0.toIsLogConeData
  obtain ⟨hcd1, -⟩ := logGrRed_isConeCompletionData hS1c.toIsLogConeData
  have := coneCompletion_isNoetherianRing_of_data hcd
  have := coneCompletion_isNoetherianRing_of_data hcd1
  obtain ⟨B, hB⟩ := coneCompletion_exists_bound (𝒜 := logGrRedGrading x Y e N nY nE)
  obtain ⟨B', hB'⟩ := coneCompletion_exists_bound (𝒜 := logGrRedGrading x₁ Y₁ e N nY nE)
  obtain ⟨Ψ, hΨ⟩ := compareLevels_completionEquiv hB hB' φ.toRingEquiv hgr hgr'
  have hmap := logDropHomLift_level_map Ψ _ _ _ (hlev i)
  have hΨx : Ψ (logDropConeMk x Y e N nY nE (xc i)) = logDropConeMk x₁ Y₁ e N nY nE
      (logGrRedMk x₁ Y₁ e N nY nE (logConeX x₁ Y₁ e N nY nE i)) := by
    rw [hΨ, ← hbxc i]
    exact congrArg _ (hφ _ (logVertexX x₁ Y₁ e N nY nE i) (hbx i))
  have hΨY : ∀ j, Ψ (logDropConeMk x Y e N nY nE (Yc j)) = logDropConeMk x₁ Y₁ e N nY nE
      (logGrRedMk x₁ Y₁ e N nY nE (Ideal.Quotient.mk _ (logVertexY x₁ Y₁ e N nY nE j))) := by
    intro j
    rw [hΨ, ← hbYc j]
    exact congrArg _ (hφ _ (logVertexY x₁ Y₁ e N nY nE j) (hbY j))
  have hΨE : ∀ j, Ψ (logDropConeE x Y e N nY nE j) = logDropConeE x₁ Y₁ e N nY nE j := by
    intro j
    unfold logDropConeE
    rw [hΨ]
    exact congrArg _ (hφ (logVertexE x Y e N nY nE j) (logVertexE x₁ Y₁ e N nY nE j) rfl)
  have hfam : (fun k => Ψ (Fin.append (fun j => logDropConeMk x Y e N nY nE (Yc j))
      (logDropConeE x Y e N nY nE) k)) =
      Fin.append (fun j => logDropConeMk x₁ Y₁ e N nY nE
        (logGrRedMk x₁ Y₁ e N nY nE (Ideal.Quotient.mk _ (logVertexY x₁ Y₁ e N nY nE j))))
        (logDropConeE x₁ Y₁ e N nY nE) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact hΨY j
    · simp only [Fin.append_right]
      exact hΨE j
  rw [hΨx, hfam] at hmap
  exact hmap

end DropHomLiftMain

end LargeCharacteristic.Mixed

end
