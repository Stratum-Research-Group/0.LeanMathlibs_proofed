import LargeCharacteristic.Mixed.LogGerm.Special
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Mixed.LogGerm.Transport

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Drop

variable {O : Type u} [CommRing O] [IsLocalRing O] {s m a : ℕ} (x : Fin m → O) (Y : Fin a → O)
  (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

def logVertexIdeal : Ideal (logVertexAlgebra x Y e N nY nE) :=
  (maximalIdeal O).map (algebraMap O (logVertexAlgebra x Y e N nY nE)) ⊔
    Ideal.span ({logVertexT x Y e N nY nE} ∪ Set.range (logVertexX x Y e N nY nE) ∪
      Set.range (logVertexY x Y e N nY nE) ∪ Set.range (logVertexE x Y e N nY nE))

private theorem logVertexIdeal_coeff_neg_mem (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (f : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) (hl : l 0 < 0) :
    (f : Laurent O 1).coeff l ∈ maximalIdeal O := by
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction
    (p := fun f _ => ∀ l : Fin 1 → ℤ, l 0 < 0 → f.coeff l ∈ maximalIdeal O) ?_ ?_ ?_ ?_ hf l hl
  · intro g hg l hl
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · exfalso
        have h0 := congrFun h 0
        simp at h0
        omega
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hx i
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hY j
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact he j
      · exact zero_mem _
  · intro r l hl
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have h0 := congrFun h 0
      simp at h0
      omega
    · exact zero_mem _
  · intro f g _ _ ihf ihg l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (ihf l hl) (ihg l hl)
  · intro f g _ _ ihf ihg l hl
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    split_ifs with h
    · have h0 : m₁ 0 + m₂ 0 = l 0 := by
        have := congrFun h 0
        simpa using this
      rcases lt_or_ge (m₁ 0) 0 with h1 | h1
      · exact Ideal.mul_mem_right _ _ (ihf m₁ h1)
      · exact Ideal.mul_mem_left _ _ (ihg m₂ (by omega))
    · exact zero_mem _

private def logVertexIdealJ :
    Ideal (logVertexAlgebra x Y e N nY nE) where
  carrier := {f | ∀ r : logVertexAlgebra x Y e N nY nE,
    ((r : Laurent O 1) * (f : Laurent O 1)).coeff 0 ∈ maximalIdeal O}
  add_mem' := by
    intro f g hf hg r
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at hf hg ⊢
    exact add_mem (hf r) (hg r)
  zero_mem' := by
    intro r
    simp
  smul_mem' := by
    intro c f hf r
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hf ⊢
    have := hf (r * c)
    rw [Subalgebra.coe_mul, mul_assoc] at this
    exact this

private theorem logVertexIdeal_le_J (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O) :
    logVertexIdeal x Y e N nY nE ≤ logVertexIdealJ x Y e N nY nE := by
  have hmono : ∀ (l : Fin 1 → ℤ) (c : O) (hmem : Laurent.monomial l c ∈ logVertexAlgebra x Y e N nY nE),
      (0 < l 0 ∨ c ∈ maximalIdeal O) →
      (⟨_, hmem⟩ : logVertexAlgebra x Y e N nY nE) ∈ logVertexIdealJ x Y e N nY nE := by
    intro l c hmem hl r
    show ((r : Laurent O 1) * AddMonoidAlgebra.single l c).coeff 0 ∈ maximalIdeal O
    rw [AddMonoidAlgebra.coeff_mul_single_apply]
    rcases hl with hl | hl
    · refine Ideal.mul_mem_right _ _ (logVertexIdeal_coeff_neg_mem x Y e N nY nE hx hY he r _ ?_)
      simp
      omega
    · exact Ideal.mul_mem_left _ _ hl
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    have hmem : Laurent.monomial 0 c ∈ logVertexAlgebra x Y e N nY nE :=
      (logVertexAlgebra x Y e N nY nE).algebraMap_mem c
    have := hmono 0 c hmem (Or.inr hc)
    exact this
  · rw [Ideal.span_le]
    intro g hg
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hmono _ 1 _ (Or.inl (by simp))
    · exact hmono _ (x i) _ (Or.inr (hx i))
    · exact hmono _ (Y j) _ (Or.inr (hY j))
    · exact hmono _ (e j) _ (Or.inr (he j))

private theorem logVertexIdeal_ne_top (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O) :
    logVertexIdeal x Y e N nY nE ≠ ⊤ := by
  intro htop
  have h1 : (1 : logVertexAlgebra x Y e N nY nE) ∈ logVertexIdealJ x Y e N nY nE :=
    logVertexIdeal_le_J x Y e N nY nE hx hY he (htop ▸ Submodule.mem_top)
  have := h1 1
  simp only [OneMemClass.coe_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one, add_zero] at this
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)

private theorem logVertexIdeal_exists_const :
    ∀ f : logVertexAlgebra x Y e N nY nE, ∃ c : O,
      Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) f =
        Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) (algebraMap O _ c) := by
  rintro ⟨f, hf⟩
  refine Algebra.adjoin_induction (p := fun f hf => ∃ c : O,
      Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) ⟨f, hf⟩ =
        Ideal.Quotient.mk (logVertexIdeal x Y e N nY nE) (algebraMap O _ c)) ?_ ?_ ?_ ?_ hf
  · intro g hg
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.mem_sup_right
    apply Ideal.subset_span
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  · intro r
    exact ⟨r, rfl⟩
  · rintro f g hf hg ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    rw [map_add, map_add, ← hc, ← hd]
    rfl
  · rintro f g hf hg ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [map_mul, map_mul, ← hc, ← hd]
    rfl

theorem logVertexIdeal_isMaximal (hx : ∀ i, x i ∈ maximalIdeal O)
    (hY : ∀ j, Y j ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O) :
    (logVertexIdeal x Y e N nY nE).IsMaximal := by
  set V := logVertexIdeal x Y e N nY nE with hVdef
  let ψ : O →+* logVertexAlgebra x Y e N nY nE ⧸ V :=
    (Ideal.Quotient.mk V).comp (algebraMap O (logVertexAlgebra x Y e N nY nE))
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := logVertexIdeal_exists_const x Y e N nY nE f
    exact ⟨c, hc.symm⟩
  have hker : RingHom.ker ψ = maximalIdeal O := by
    apply le_antisymm
    · apply IsLocalRing.le_maximalIdeal
      intro htop
      apply logVertexIdeal_ne_top x Y e N nY nE hx hY he
      rw [← hVdef, Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : (1 : O) ∈ RingHom.ker ψ := htop ▸ Submodule.mem_top
      have h2 := RingHom.mem_ker.mp h1
      rw [map_one] at h2
      rw [map_one]
      exact h2
    · intro c hc
      rw [RingHom.mem_ker]
      show Ideal.Quotient.mk V (algebraMap O _ c) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc)
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hf : IsField (O ⧸ maximalIdeal O) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal O)
  exact MulEquiv.isField hf
    ((Ideal.quotEquivOfEq hker).symm.trans (RingHom.quotientKerEquivOfSurjective hψ)).toMulEquiv.symm

def logDropFamily (q : Ideal (logVertexAlgebra x Y e N nY nE)) [q.IsPrime] :
    Fin (s + 1) → logCompletion (Localization.AtPrime q) :=
  Fin.cons (algebraMap _ (logCompletion (Localization.AtPrime q))
      (algebraMap _ (Localization.AtPrime q) (logVertexT x Y e N nY nE)))
    fun j => algebraMap _ (logCompletion (Localization.AtPrime q))
      (algebraMap _ (Localization.AtPrime q) (logVertexE x Y e N nY nE j))

end Drop

section Steps

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

abbrev logDropRing [(logVertexIdeal x Y e N nY nE).IsPrime] : Type u :=
  logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE))

def logDropMk [(logVertexIdeal x Y e N nY nE).IsPrime] (z : logVertexAlgebra x Y e N nY nE) :
    logDropRing x Y e N nY nE :=
  algebraMap _ (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
    (algebraMap _ (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) z)

def logDropX [(logVertexIdeal x Y e N nY nE).IsPrime] (i : Fin m) : logDropRing x Y e N nY nE :=
  logDropMk x Y e N nY nE (logVertexX x Y e N nY nE i)

def logDropY [(logVertexIdeal x Y e N nY nE).IsPrime] (j : Fin a) : logDropRing x Y e N nY nE :=
  logDropMk x Y e N nY nE (logVertexY x Y e N nY nE j)

def logDropU [(logVertexIdeal x Y e N nY nE).IsPrime] (u : Fin f → D) (k : Fin f) :
    logDropRing x Y e N nY nE :=
  logDropMk x Y e N nY nE (algebraMap D (logVertexAlgebra x Y e N nY nE) (u k))

variable {x Y e N nY nE}

structure IsLogDropData (p₀ d : ℕ) (g : Gauge (d + 2)) (x : Fin m → D) (Y : Fin a → D)
    (u : Fin f → D) (w : Fin a → ℚ) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) : Prop where
  germ : IsLogGerm D e p₀ (d + 2)
  dim_le : ringKrullDim D ≤ (d : WithBot ℕ∞)
  good : ∀ p, p₀ ≤ p → g.Good p
  lift : IsLogGermLift (e := e) g x Y u w
  mem : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w
  allowed : logEpStar D e g g ≠ 0 ∨ ((ringChar (ResidueField D) : ℕ) : D) = 0
  N_pos : 0 < N
  w_eq : ∀ j, w j = (nY j : ℚ) / N
  ep_eq : ∀ j, logEpStar D e g g j = (nE j : ℚ) / N

end Steps

end LargeCharacteristic.Mixed

end
