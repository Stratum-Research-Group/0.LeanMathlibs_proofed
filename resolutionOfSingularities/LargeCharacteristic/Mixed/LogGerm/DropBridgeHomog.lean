import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone
import LargeCharacteristic.Mixed.LogGerm.CompareLevels
import LargeCharacteristic.Mixed.LogGerm.LogLevelStable
import LargeCharacteristic.Mixed.LogGerm.LiftDecompose
import LargeCharacteristic.Mixed.LogGerm.DropRecognise

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeHomogGeneric

variable {A H : Type u} [CommRing A] [CommRing H] [Algebra A H] {𝒜 : ℕ → Submodule A H}
  [GradedAlgebra 𝒜] {σ : Type} [Fintype σ] {deg : σ → ℕ} {φ : MvPolynomial σ A →ₐ[A] H}

theorem dropBridgeHomog_scale_homogeneous [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (h𝒜 : IsConeCompletionData 𝒜 deg φ) (t : Aˣ)
    (τ : coneCompletion 𝒜 ≃+* coneCompletion 𝒜)
    (hτ : ∀ a h, coneComponent 𝒜 a (τ h) = ((t : A) ^ a) • coneComponent 𝒜 a h)
    {k : ℕ} {z : H} (hz : z ∈ 𝒜 k) :
    τ (algebraMap H (coneCompletion 𝒜) z) =
      algebraMap H (coneCompletion 𝒜) (algebraMap A H ((t : A) ^ k)) *
        algebraMap H (coneCompletion 𝒜) z := by
  obtain ⟨-, halg, -, -, hsep, -, -⟩ := coneComponent_spec 𝒜 h𝒜
  rw [← sub_eq_zero]
  apply hsep
  intro b
  rw [coneComponent_sub, hτ, ← map_mul, halg, halg, ← Algebra.smul_def]
  have hz' : ((t : A) ^ k) • z ∈ 𝒜 k := Submodule.smul_mem _ _ hz
  by_cases hb : b = k
  · subst hb
    rw [DirectSum.decompose_of_mem_same 𝒜 hz, DirectSum.decompose_of_mem_same 𝒜 hz', sub_self]
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hz (Ne.symm hb),
      DirectSum.decompose_of_mem_ne 𝒜 hz' (Ne.symm hb), smul_zero, sub_self]

end DropBridgeHomogGeneric

section DropBridgeHomogCone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem dropBridgeHomog_e_mem_grading (j : Fin s) :
    logGrRedE x Y e N nY nE j ∈ logGrRedGrading x Y e N nY nE (nE j) :=
  Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩

theorem dropBridgeHomog_base (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE) :
    ∃ _ : IsLocalRing (logConeBase x Y e N nY nE),
      IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) ∧
      Infinite (ResidueField (logConeBase x Y e N nY nE)) := by
  have hD := hS.germ
  have := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have hSd := (logDropBridge_setting hS).1.toIsLogConeData
  have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ :=
    (logConeBase_equiv hSd).1.ne_top
  let hloc : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hPtop
  refine ⟨hloc, sepFinite_quotient_isAdicComplete _ hPtop, ?_⟩
  have : Infinite (ResidueField D) := hD.infinite_residueField
  let q : D →+* ResidueField (logConeBase x Y e N nY nE) :=
    (IsLocalRing.residue _).comp (Ideal.Quotient.mk _)
  have hq : ∀ z ∈ maximalIdeal D, q z = 0 := by
    intro z hz
    show IsLocalRing.residue _ (Ideal.Quotient.mk _ z) = 0
    rw [IsLocalRing.residue_eq_zero_iff,
      ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hz
  let φ : ResidueField D →+* ResidueField (logConeBase x Y e N nY nE) :=
    Ideal.Quotient.lift (maximalIdeal D) q hq
  exact Infinite.of_injective φ φ.injective

theorem dropBridgeHomog_componentStable (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (J : Ideal (logDropCone x Y e N nY nE))
    (hJ : ∀ τ : logDropCone x Y e N nY nE ≃+* logDropCone x Y e N nY nE,
      (∀ j, ∃ c : (logDropCone x Y e N nY nE)ˣ,
        τ (logDropConeE x Y e N nY nE j) = c * logDropConeE x Y e N nY nE j) →
      ∀ h ∈ J, τ h ∈ J)
    {h : logDropCone x Y e N nY nE} (hh : h ∈ J) (k : ℕ) :
    logDropConeMk x Y e N nY nE (coneComponent (logGrRedGrading x Y e N nY nE) k h) ∈ J := by
  obtain ⟨hloc, hcompl, hinf⟩ := dropBridgeHomog_base hS
  have := hS.germ.isNoetherianRing
  have hcd := (logGrRed_isConeCompletionData (logDropBridge_setting hS).1.toIsLogConeData).1
  refine coneComponent_mem_of_stable (logGrRedGrading x Y e N nY nE) hcd J
    (fun t z hz => ?_) hh k
  obtain ⟨τ, hτ⟩ := (coneCompletion_extend (logGrRedGrading x Y e N nY nE) hcd).2 t
  refine ⟨τ z, hJ τ (fun j => ?_) z hz, fun b => hτ b z⟩
  have hu : IsUnit (logDropConeMk x Y e N nY nE
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) ((t : _) ^ nE j))) :=
    ((t.isUnit.pow (nE j)).map _).map _
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact dropBridgeHomog_scale_homogeneous hcd t τ hτ (dropBridgeHomog_e_mem_grading j)

end DropBridgeHomogCone

section DropBridgeHomogAssembly

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem dropBridgeHomog_lift_of_sub {R : Type u} [CommRing R] [IsLocalRing R] {t : ℕ}
    {ε : Fin t → R} {Ng : ℕ} {gg : Gauge Ng} {m' a' f' : ℕ} {x₀ x' : Fin m' → R}
    {Y₀ Y' : Fin a' → R} {u₀ : Fin f' → R} {w₀ : Fin a' → ℚ}
    (hL : IsLogGermLift (e := ε) gg x₀ Y₀ u₀ w₀)
    (hx : ∀ i, x' i - x₀ i ∈ Ideal.span (Set.range ε))
    (hY : ∀ j, Y' j - Y₀ j ∈ Ideal.span (Set.range ε)) :
    IsLogGermLift (e := ε) gg x' Y' u₀ w₀ := by
  obtain ⟨hspan, hdim, hw, hpsi, hx0⟩ := hL
  have hmk : ∀ z z' : R, z' - z ∈ Ideal.span (Set.range ε) →
      logStratumMk R ε z' = logStratumMk R ε z := fun z z' h => by
    rw [Ideal.Quotient.eq]
    exact Ideal.le_radical h
  have hYs : (fun j => logStratumMk R ε (Y' j)) = fun j => logStratumMk R ε (Y₀ j) :=
    funext fun j => hmk _ _ (hY j)
  refine ⟨?_, hdim, hw, hpsi, fun i => ?_⟩
  · rw [← hspan]
    have hE : ∀ (S : Set R), Ideal.span (Set.range ε) ≤ Ideal.span (S ∪ Set.range ε) :=
      fun S => Ideal.span_mono Set.subset_union_right
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · rw [← sub_add_cancel (x' i) (x₀ i)]
        exact add_mem (hE _ (hx i))
          (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      · rw [← sub_add_cancel (Y' j) (Y₀ j)]
        exact add_mem (hE _ (hY j))
          (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    · rw [Ideal.span_le]
      rintro z (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · rw [← sub_sub_cancel (x' i) (x₀ i)]
        exact sub_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) (hE _ (hx i))
      · rw [← sub_sub_cancel (Y' j) (Y₀ j)]
        exact sub_mem (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))) (hE _ (hY j))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [hmk _ _ (hx i), hYs]
    exact hx0 i

theorem dropBridgeHomog_core (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)] {f₀ : ℕ} (u₀ : Fin f₀ → logDropCone x Y e N nY nE)
    {a₁ : ℕ} {Y₁ : Fin a₁ → logDropCone x Y e N nY nE} {w₁ : Fin a₁ → ℚ} {ε' : Fin s → ℝ}
    (hstab : ∀ r : ℝ, ∀ τ : logDropCone x Y e N nY nE ≃+* logDropCone x Y e N nY nE,
      (∀ j, ∃ c : (logDropCone x Y e N nY nE)ˣ,
        τ (logDropConeE x Y e N nY nE j) = c * logDropConeE x Y e N nY nE j) →
      ∀ h ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
          (Fin.append (fun j => (w₁ j : ℝ)) ε') r,
        τ h ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
          (Fin.append (fun j => (w₁ j : ℝ)) ε') r)
    (hdx : ∀ i, ∃ y ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
        (Fin.append (fun j => (w₁ j : ℝ)) ε') 1,
      logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) - y ∈
        Ideal.span (Set.range (logDropConeE x Y e N nY nE)))
    (hdY : ∀ j, ∃ y ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
        (Fin.append (fun j => (w₁ j : ℝ)) ε') (w j),
      logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) - y ∈
        Ideal.span (Set.range (logDropConeE x Y e N nY nE)))
    (hL₀ : IsLogGermLift (e := logDropConeE x Y e N nY nE) g
      (fun i => logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))
      (fun j => logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE
        (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)))) u₀ w)
    (hrec : ∀ (x' : Fin m → logDropCone x Y e N nY nE) (Y' : Fin a → logDropCone x Y e N nY nE),
      IsLogGermLift (e := logDropConeE x Y e N nY nE) g x' Y' u₀ w →
      (∀ i, x' i ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
        (Fin.append (fun j => (w₁ j : ℝ)) ε') 1) →
      (∀ j, Y' j ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
        (Fin.append (fun j => (w₁ j : ℝ)) ε') (w j)) →
      ε' ∈ logOmega (e := logDropConeE x Y e N nY nE) x' Y' w) :
    ∃ (xc : Fin m → logGrRed x Y e N nY nE) (Yc : Fin a → logGrRed x Y e N nY nE),
      (∀ i, xc i ∈ logGrRedGrading x Y e N nY nE N) ∧
      (∀ j, Yc j ∈ logGrRedGrading x Y e N nY nE (nY j)) ∧
      (∀ i, xc i - logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      (∀ j, Yc j - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      ε' ∈ logOmega (e := logDropConeE x Y e N nY nE)
        (fun i => logDropConeMk x Y e N nY nE (xc i))
        (fun j => logDropConeMk x Y e N nY nE (Yc j)) w := by
  obtain ⟨hloc, hcompl, hinf⟩ := dropBridgeHomog_base hS
  have := hS.germ.isNoetherianRing
  have hcd := (logGrRed_isConeCompletionData (logDropBridge_setting hS).1.toIsLogConeData).1
  obtain ⟨hmem, halg, -, -, -, -, -⟩ := coneComponent_spec (logGrRedGrading x Y e N nY nE) hcd
  have hcomp : ∀ r h, h ∈ valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
      (Fin.append (fun j => (w₁ j : ℝ)) ε') r → ∀ k,
      logDropConeMk x Y e N nY nE (coneComponent (logGrRedGrading x Y e N nY nE) k h) ∈
        valuativeLevel (Fin.append Y₁ (logDropConeE x Y e N nY nE))
          (Fin.append (fun j => (w₁ j : ℝ)) ε') r :=
    fun r h hh k => dropBridgeHomog_componentStable hS _ (hstab r) hh k
  have hEhom : (Ideal.span (Set.range (logGrRedE x Y e N nY nE))).IsHomogeneous
      (logGrRedGrading x Y e N nY nE) := by
    apply Ideal.homogeneous_span
    rintro z ⟨j, rfl⟩
    exact ⟨nE j, dropBridgeHomog_e_mem_grading j⟩
  have hspanE : Ideal.span (Set.range (logDropConeE x Y e N nY nE)) =
      (Ideal.span (Set.range (logGrRedE x Y e N nY nE))).map (logDropConeMk x Y e N nY nE) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hcv3 : ∀ z ∈ Ideal.span (Set.range (logDropConeE x Y e N nY nE)), ∀ k,
      coneComponent (logGrRedGrading x Y e N nY nE) k z ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE)) := fun z hz k =>
    coneComponent_mem_of_isHomogeneous _ hcd _ hEhom (hspanE ▸ hz) k
  have hkey : ∀ (k : ℕ) (z₀ : logGrRed x Y e N nY nE) (y : logDropCone x Y e N nY nE),
      z₀ ∈ logGrRedGrading x Y e N nY nE k →
      logDropConeMk x Y e N nY nE z₀ - y ∈ Ideal.span (Set.range (logDropConeE x Y e N nY nE)) →
      coneComponent (logGrRedGrading x Y e N nY nE) k y - z₀ ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE)) := by
    intro k z₀ y hz₀ hy
    have h1 := hcv3 _ hy k
    rw [coneComponent_sub, halg, DirectSum.decompose_of_mem_same _ hz₀] at h1
    rw [← neg_sub]
    exact neg_mem h1
  have hdiff : ∀ (k : ℕ) (z₀ : logGrRed x Y e N nY nE),
      z₀ ∈ logGrRedGrading x Y e N nY nE k → ∀ y : logGrRed x Y e N nY nE,
      y - z₀ ∈ Ideal.span (Set.range (logGrRedE x Y e N nY nE)) →
      logDropConeMk x Y e N nY nE y - logDropConeMk x Y e N nY nE z₀ ∈
        Ideal.span (Set.range (logDropConeE x Y e N nY nE)) := by
    intro k z₀ _ y hy
    rw [← map_sub, hspanE]
    exact Ideal.mem_map_of_mem _ hy
  choose yx hyx hgx using hdx
  choose yY hyY hgY using hdY
  refine ⟨fun i => coneComponent (logGrRedGrading x Y e N nY nE) N (yx i),
    fun j => coneComponent (logGrRedGrading x Y e N nY nE) (nY j) (yY j),
    fun i => hmem _ _, fun j => hmem _ _,
    fun i => hkey _ _ _ (compareLevels_x_mem_grading i) (hgx i),
    fun j => hkey _ _ _ (compareLevels_Y_mem_grading j) (hgY j), ?_⟩
  refine hrec _ _ (dropBridgeHomog_lift_of_sub hL₀
    (fun i => hdiff _ _ (compareLevels_x_mem_grading i) _
      (hkey _ _ _ (compareLevels_x_mem_grading i) (hgx i)))
    (fun j => hdiff _ _ (compareLevels_Y_mem_grading j) _
      (hkey _ _ _ (compareLevels_Y_mem_grading j) (hgY j))))
    (fun i => hcomp _ _ (hyx i) N) (fun j => hcomp _ _ (hyY j) (nY j))

theorem dropBridgeHomog_main (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    {m₁ a₁ f₁ : ℕ} {x₁ : Fin m₁ → logDropCone x Y e N nY nE}
    {Y₁ : Fin a₁ → logDropCone x Y e N nY nE} {u₁ : Fin f₁ → logDropCone x Y e N nY nE}
    {w₁ : Fin a₁ → ℚ}
    (hL₁ : IsLogGermLift (e := logDropConeE x Y e N nY nE) g x₁ Y₁ u₁ w₁)
    {ε' : Fin s → ℝ} (hε' : ε' ∈ logOmega (e := logDropConeE x Y e N nY nE) x₁ Y₁ w₁)
    (hL₀ : IsLogGermLift (e := logDropConeE x Y e N nY nE) g
      (fun i => logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))
      (fun j => logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
      (fun k => logDropConeMk x Y e N nY nE (algebraMap D (logGrRed x Y e N nY nE) (u k))) w) :
    ∃ (xc : Fin m → logGrRed x Y e N nY nE) (Yc : Fin a → logGrRed x Y e N nY nE),
      (∀ i, xc i ∈ logGrRedGrading x Y e N nY nE N) ∧
      (∀ j, Yc j ∈ logGrRedGrading x Y e N nY nE (nY j)) ∧
      (∀ i, xc i - logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      (∀ j, Yc j - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      ε' ∈ logOmega (e := logDropConeE x Y e N nY nE)
        (fun i => logDropConeMk x Y e N nY nE (xc i))
        (fun j => logDropConeMk x Y e N nY nE (Yc j)) w := by
  obtain ⟨hG, -, -⟩ := logDropBridge_isLogGerm hS
  have hg : g.Good (ringChar (ResidueField (logDropCone x Y e N nY nE))) :=
    hS.good _ hG.le_residueChar
  obtain ⟨hdx, hdY⟩ := logLiftDecompose_main g hG rfl hg hL₀ hL₁ hε'
  refine dropBridgeHomog_core hS _ (Y₁ := Y₁) (w₁ := w₁) (ε' := ε') (fun r τ hτ z hz => ?_)
    (fun i => ?_) (fun j => ?_) hL₀
    (fun x' Y' hL' hx' hY' => logDropRecognise_of_levels g hG rfl hg hL₁ hL' hε' hx' hY')
  · choose c hc using hτ
    exact logLevelStable_mem g hG rfl hg hL₁ hε' τ (fun j => (c j : logDropCone x Y e N nY nE))
      (fun j => (c j).isUnit) hc r hz
  · obtain ⟨y, hy, h, hh, he⟩ := hdx i
    refine ⟨y, hy, ?_⟩
    rw [he, add_sub_cancel_left]
    exact hh
  · obtain ⟨y, hy, h, hh, he⟩ := hdY j
    refine ⟨y, hy, ?_⟩
    rw [he, add_sub_cancel_left]
    exact hh

end DropBridgeHomogAssembly

end LargeCharacteristic.Mixed

end

