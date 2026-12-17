import LargeCharacteristic.Mixed.LogGerm.DropDefs
import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.DropInv
import LargeCharacteristic.Mixed.LogGerm.DropBridgeLift
import LargeCharacteristic.Mixed.LogGerm.DropBridgeTerms

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropFactsDim

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropDim_coeff_single (k l : Fin 1 → ℤ) (c : D) :
    (AddMonoidAlgebra.single k c : Laurent D 1).coeff l = if k = l then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem logDropDim_coeff_neg (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    (z : logVertexAlgebra x Y e N nY nE) (l : Fin 1 → ℤ) (hl : l 0 < 0) :
    (z : Laurent D 1).coeff l ∈ maximalIdeal D := by
  have hsingle : ∀ (k l : Fin 1 → ℤ) (c : D), l 0 < 0 → (k 0 < 0 → c ∈ maximalIdeal D) →
      (AddMonoidAlgebra.single k c : Laurent D 1).coeff l ∈ maximalIdeal D := by
    intro k l c hl hc
    rw [logDropDim_coeff_single]
    split_ifs with h
    · subst h
      exact hc hl
    · exact zero_mem _
  obtain ⟨z, hz⟩ := z
  revert l
  refine Algebra.adjoin_induction
    (p := fun z _ => ∀ l : Fin 1 → ℤ, l 0 < 0 → z.coeff l ∈ maximalIdeal D) ?_ ?_ ?_ ?_ hz
  · intro g hg l hl
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hsingle (Pi.single 0 1) l 1 hl (fun h => absurd h (by simp))
    · exact hsingle _ l _ hl (fun _ => hx i)
    · exact hsingle _ l _ hl (fun _ => hY j)
    · exact hsingle _ l _ hl (fun _ => he j)
  · intro r l hl
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
    exact hsingle 0 l _ hl (fun h => absurd h (by simp))
  · intro f g _ _ hf hg l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hf l hl) (hg l hl)
  · intro f g _ _ hf hg l hl
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    split_ifs with h
    · have h0 : m₁ 0 + m₂ 0 = l 0 := by
        have := congrFun h 0
        simpa using this
      rcases lt_or_ge (m₁ 0) 0 with h1 | h1
      · exact Ideal.mul_mem_right _ _ (hf m₁ h1)
      · exact Ideal.mul_mem_left _ _ (hg m₂ (by omega))
    · exact zero_mem _

private def logDropDimK : Ideal (logVertexAlgebra x Y e N nY nE) where
  carrier := {z | ∀ r : logVertexAlgebra x Y e N nY nE,
    ((r * z : logVertexAlgebra x Y e N nY nE) : Laurent D 1).coeff 0 ∈ maximalIdeal D}
  add_mem' := by
    intro f g hf hg r
    have h1 := hf r
    have h2 := hg r
    rw [mul_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem h1 h2
  zero_mem' := by
    intro r
    simp
  smul_mem' := by
    intro c f hf r
    have h1 := hf (r * c)
    rw [smul_eq_mul, ← mul_assoc]
    exact h1

private theorem logDropDim_le_K (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D) :
    logVertexIdeal x Y e N nY nE ≤ logDropDimK x Y e N nY nE := by
  have hgen : ∀ (k : Fin 1 → ℤ) (c : D)
      (hk : (AddMonoidAlgebra.single k c : Laurent D 1) ∈ logVertexAlgebra x Y e N nY nE),
      (0 < k 0 ∨ c ∈ maximalIdeal D) →
      (⟨_, hk⟩ : logVertexAlgebra x Y e N nY nE) ∈ logDropDimK x Y e N nY nE := by
    intro k c hk hc r
    show ((r : Laurent D 1) * AddMonoidAlgebra.single k c).coeff 0 ∈ maximalIdeal D
    rw [AddMonoidAlgebra.coeff_mul_single_apply]
    rcases hc with hc | hc
    · refine Ideal.mul_mem_right _ _ (logDropDim_coeff_neg x Y e N nY nE hx hY he r _ ?_)
      simp only [zero_add, Pi.neg_apply]
      omega
    · exact Ideal.mul_mem_left _ _ hc
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap]
    exact hgen 0 c ((logVertexAlgebra x Y e N nY nE).algebraMap_mem c) (Or.inr hc)
  · rw [Ideal.span_le]
    rintro g (((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hgen (Pi.single 0 1) 1 _ (Or.inl (by simp))
    · exact hgen _ (x i) _ (Or.inr (hx i))
    · exact hgen _ (Y j) _ (Or.inr (hY j))
    · exact hgen _ (e j) _ (Or.inr (he j))

private theorem logDropDim_coeff_zero (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    {v : logVertexAlgebra x Y e N nY nE} (hv : v ∈ logVertexIdeal x Y e N nY nE) :
    (v : Laurent D 1).coeff 0 ∈ maximalIdeal D := by
  have := logDropDim_le_K x Y e N nY nE hx hY he hv 1
  rwa [one_mul] at this

private theorem logDropDim_exists_const (z : logVertexAlgebra x Y e N nY nE) :
    ∃ c : D, z - algebraMap D _ c ∈ logVertexIdeal x Y e N nY nE := by
  obtain ⟨z, hz⟩ := z
  refine Algebra.adjoin_induction (p := fun z hz => ∃ c : D,
      (⟨z, hz⟩ : logVertexAlgebra x Y e N nY nE) - algebraMap D _ c ∈
        logVertexIdeal x Y e N nY nE) ?_ ?_ ?_ ?_ hz
  · intro g hg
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
  · intro r
    refine ⟨r, ?_⟩
    have : (⟨algebraMap D (Laurent D 1) r, (logVertexAlgebra x Y e N nY nE).algebraMap_mem r⟩ :
        logVertexAlgebra x Y e N nY nE) = algebraMap D _ r := rfl
    rw [this, sub_self]
    exact zero_mem _
  · rintro f g hf hg ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    have e1 : (⟨f + g, add_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) =
        ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
    rw [e1, map_add]
    convert add_mem hc hd using 1
    ring
  · rintro f g hf hg ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    have e1 : (⟨f * g, mul_mem hf hg⟩ : logVertexAlgebra x Y e N nY nE) =
        ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
    rw [e1, map_mul]
    convert add_mem (Ideal.mul_mem_right (⟨g, hg⟩ : logVertexAlgebra x Y e N nY nE) _ hc)
      (Ideal.mul_mem_left _ (algebraMap D (logVertexAlgebra x Y e N nY nE) c) hd) using 1
    ring

private theorem logDropDim_coeff_alg (c : D) (l : Fin 1 → ℤ) :
    ((algebraMap D (logVertexAlgebra x Y e N nY nE) c : logVertexAlgebra x Y e N nY nE) :
      Laurent D 1).coeff l = if (0 : Fin 1 → ℤ) = l then c else 0 :=
  logDropDim_coeff_single 0 l c

private theorem logDropDim_mem_of_coeff (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    (z : logVertexAlgebra x Y e N nY nE) (hz : ∀ l, (z : Laurent D 1).coeff l ∈ maximalIdeal D) :
    z ∈ logVertexIdeal x Y e N nY nE := by
  obtain ⟨c, hc⟩ := logDropDim_exists_const x Y e N nY nE z
  have h0 := logDropDim_coeff_zero x Y e N nY nE hx hY he hc
  rw [Subalgebra.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    logDropDim_coeff_alg, if_pos rfl] at h0
  have hcm : c ∈ maximalIdeal D := by
    have := sub_mem (hz 0) h0
    rwa [sub_sub_cancel] at this
  have hcV : algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈ logVertexIdeal x Y e N nY nE :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hcm)
  have := add_mem hc hcV
  rwa [sub_add_cancel] at this

end DropFactsDim

section DropFactsDim2

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private def logDropDimPhi (P : Ideal D) :
    logVertexAlgebra x Y e N nY nE →+* AddMonoidAlgebra (D ⧸ P) (Fin 1 → ℤ) :=
  (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Ideal.Quotient.mk P)).comp
    (logVertexAlgebra x Y e N nY nE).val.toRingHom

private theorem logDropDimPhi_mem_ker (P : Ideal D) (z : logVertexAlgebra x Y e N nY nE) :
    z ∈ RingHom.ker (logDropDimPhi x Y e N nY nE P) ↔
      ∀ l, (z : Laurent D 1).coeff l ∈ P := by
  rw [RingHom.mem_ker, ← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h l
    have := congrArg (fun q => q l) h
    simp only [logDropDimPhi, RingHom.coe_comp, Function.comp_apply,
      AddMonoidAlgebra.coeff_mapRingHom, Finsupp.coe_zero, Pi.zero_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · intro h
    ext l
    simp only [logDropDimPhi, RingHom.coe_comp, Function.comp_apply,
      AddMonoidAlgebra.coeff_mapRingHom, Finsupp.coe_zero, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h l)

private def logDropDimLift : PrimeSpectrum D → PrimeSpectrum (logVertexAlgebra x Y e N nY nE) :=
  fun P => ⟨RingHom.ker (logDropDimPhi x Y e N nY nE P.asIdeal), RingHom.ker_isPrime _⟩

private theorem logDropDimLift_strictMono : StrictMono (logDropDimLift x Y e N nY nE) := by
  intro P Q hPQ
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPQ ⊢
  refine lt_of_le_of_ne ?_ ?_
  · intro z hz
    rw [logDropDimLift, logDropDimPhi_mem_ker] at hz ⊢
    exact fun l => hPQ.le (hz l)
  · intro heq
    obtain ⟨c, hcQ, hcP⟩ := SetLike.exists_of_lt hPQ
    have hQ : algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈ (logDropDimLift x Y e N nY nE Q).asIdeal := by
      rw [logDropDimLift, logDropDimPhi_mem_ker]
      intro l
      rw [logDropDim_coeff_alg]
      split_ifs
      · exact hcQ
      · exact zero_mem _
    rw [← heq, logDropDimLift, logDropDimPhi_mem_ker] at hQ
    have := hQ 0
    rw [logDropDim_coeff_alg, if_pos rfl] at this
    exact hcP this

private theorem logDropDim_height_ge (hx : ∀ i, x i ∈ maximalIdeal D)
    (hY : ∀ j, Y j ∈ maximalIdeal D) (he : ∀ j, e j ∈ maximalIdeal D)
    [(logVertexIdeal x Y e N nY nE).IsPrime] :
    (maximalIdeal D).height + 1 ≤ (logVertexIdeal x Y e N nY nE).height := by
  let mP : PrimeSpectrum D := ⟨maximalIdeal D, inferInstance⟩
  let VP : PrimeSpectrum (logVertexAlgebra x Y e N nY nE) := ⟨logVertexIdeal x Y e N nY nE, inferInstance⟩
  have h1 : Order.height mP ≤ Order.height (logDropDimLift x Y e N nY nE mP) :=
    Order.height_le_height_apply_of_strictMono _ (logDropDimLift_strictMono x Y e N nY nE) mP
  have hlt : logDropDimLift x Y e N nY nE mP < VP := by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne ?_ ?_
    · intro z hz
      rw [logDropDimLift, logDropDimPhi_mem_ker] at hz
      exact logDropDim_mem_of_coeff x Y e N nY nE hx hY he z hz
    · intro heq
      have hT : logVertexT x Y e N nY nE ∈ (logDropDimLift x Y e N nY nE mP).asIdeal := by
        rw [heq]
        exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl))))
      rw [logDropDimLift, logDropDimPhi_mem_ker] at hT
      have := hT (Pi.single 0 1)
      have h1' : ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) :
          Laurent D 1).coeff (Pi.single 0 1) = 1 := by
        show (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1).coeff (Pi.single 0 1) = 1
        rw [logDropDim_coeff_single, if_pos rfl]
      rw [h1'] at this
      exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have h2 := Order.height_add_one_le hlt
  rw [PrimeSpectrum.height_eq_orderHeight mP, PrimeSpectrum.height_eq_orderHeight VP]
  exact le_trans (by gcongr) h2

end DropFactsDim2

section DropFactsDim3

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropDim_single_mul_tau (k : ℕ) (c : D) :
    (AddMonoidAlgebra.single (fun _ => -(k : ℤ)) c : Laurent D 1) * (Laurent.tau 0) ^ k =
      AddMonoidAlgebra.single 0 c := by
  rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

private theorem logDropDim_alg_x (i : Fin m) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (x i) =
      logVertexX x Y e N nY nE i * logVertexT x Y e N nY nE ^ N := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropDim_single_mul_tau N (x i)).symm

private theorem logDropDim_alg_y (j : Fin a) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (Y j) =
      logVertexY x Y e N nY nE j * logVertexT x Y e N nY nE ^ nY j := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropDim_single_mul_tau (nY j) (Y j)).symm

private theorem logDropDim_alg_e (j : Fin s) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) (e j) =
      logVertexE x Y e N nY nE j * logVertexT x Y e N nY nE ^ nE j := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  exact (logDropDim_single_mul_tau (nE j) (e j)).symm

private theorem logDropDim_coe_z (i : Fin (a + s)) :
    ((Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -((Fin.append nY nE i : ℕ) : ℤ)) (Fin.append Y e i) := by
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left, Fin.append_left, Fin.append_left]
    rfl
  | right j =>
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
    rfl

private theorem logDropDim_monomial (k : ℕ) (hk : 1 ≤ k) (c : D)
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k) :
    ∃ c' ∈ Ideal.span (Set.range (Fin.append (logVertexY x Y e N nY nE)
        (logVertexE x Y e N nY nE))),
      (c' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) c := by
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    refine ⟨(∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i) *
      logVertexT x Y e N nY nE ^ (∑ i, Fin.append nY nE i * β i - k), ?_, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hβ
        omega
      apply Ideal.mul_mem_right
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      apply Ideal.mul_mem_right
      exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ (Nat.pos_of_ne_zero hi)
    · rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd]
      simp only [SubmonoidClass.coe_pow, logDropDim_coe_z, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.prod_single]
      show _ * (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1) ^ _ = _
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hβ]
      push_cast
      have : ∑ c : Fin (a + s), ((β c : ℤ) * -((Fin.append nY nE c : ℕ) : ℤ)) =
          -∑ c : Fin (a + s), ((Fin.append nY nE c : ℕ) : ℤ) * (β c : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun c _ => by ring)
      linear_combination this
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a' b' _ _ ha hb =>
    obtain ⟨a'', ha', ea⟩ := ha
    obtain ⟨b'', hb', eb⟩ := hb
    exact ⟨a'' + b'', add_mem ha' hb', by rw [Subalgebra.coe_add, ea, eb, AddMonoidAlgebra.single_add]⟩
  | smul r b' _ hb =>
    obtain ⟨b'', hb', eb⟩ := hb
    refine ⟨algebraMap D _ r * b'', Ideal.mul_mem_left _ _ hb', ?_⟩
    rw [Subalgebra.coe_mul, eb, smul_eq_mul]
    show AddMonoidAlgebra.single 0 r * _ = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]

end DropFactsDim3

section DropFactsDim4

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D)
  (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem logDropDim_coe_x_pow (i : Fin m) (j : ℕ) :
    ((logVertexX x Y e N nY nE i ^ j : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -((j * N : ℕ) : ℤ)) (x i ^ j) := by
  rw [SubmonoidClass.coe_pow]
  show (AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) : Laurent D 1) ^ j = _
  rw [AddMonoidAlgebra.single_pow]
  congr 1
  funext t
  simp only [Pi.smul_apply, nsmul_eq_mul]
  push_cast
  try ring

private theorem logDropDim_x_pow_mem [IsReduced D] [IsNoetherianRing D] (hN : 0 < N) (i : Fin m)
    (hxi : x i ∈ valuativeLevel (Fin.append Y e) (fun k => ((Fin.append nY nE k : ℕ) : ℝ))
      ((N : ℕ) : ℝ)) :
    ∃ M : ℕ, logVertexX x Y e N nY nE i ^ M ∈
      Ideal.span (Set.range (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE))) := by
  obtain ⟨M, c, -, hc, heq⟩ := (valuativeLevel_iff_equation _ _ N (x i)).mp hxi
  have hex : ∀ l, ∃ c' : logVertexAlgebra x Y e N nY nE,
      c' ∈ Ideal.span (Set.range (Fin.append (logVertexY x Y e N nY nE)
        (logVertexE x Y e N nY nE))) ∧
      (1 ≤ l → (c' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ)) (c l)) := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨c', h1, h2⟩ := logDropDim_monomial x Y e N nY nE (l * N)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) (c l) (hc l)
      exact ⟨c', h1, fun _ => h2⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hl⟩
  choose c' hc'1 hc'2 using hex
  refine ⟨M, ?_⟩
  have hsum : ((logVertexX x Y e N nY nE i ^ M + ∑ l ∈ Finset.Icc 1 M,
      c' l * logVertexX x Y e N nY nE i ^ (M - l) : logVertexAlgebra x Y e N nY nE) :
        Laurent D 1) = 0 := by
    have hterm : ∀ l ∈ Finset.Icc 1 M, ((c' l * logVertexX x Y e N nY nE i ^ (M - l) :
        logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ => -((M * N : ℕ) : ℤ)) (c l * x i ^ (M - l)) := by
      intro l hl
      rw [Subalgebra.coe_mul, hc'2 l (Finset.mem_Icc.mp hl).1, logDropDim_coe_x_pow,
        AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      simp only [Pi.add_apply]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Finset.mem_Icc.mp hl).2]
      ring
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, logDropDim_coe_x_pow,
      Finset.sum_congr rfl hterm]
    have hS : ∀ r : D, (AddMonoidAlgebra.single (fun _ => -((M * N : ℕ) : ℤ)) r : Laurent D 1) =
        AddMonoidAlgebra.singleAddHom (fun _ => -((M * N : ℕ) : ℤ)) r := fun r => rfl
    simp only [hS]
    rw [← map_sum, ← map_add, heq, map_zero]
  have h0 : logVertexX x Y e N nY nE i ^ M + ∑ l ∈ Finset.Icc 1 M,
      c' l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := Subtype.ext hsum
  rw [eq_neg_of_add_eq_zero_left h0]
  exact neg_mem (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hc'1 l))

private theorem logDropDim_height_le {f : ℕ} (u : Fin f → D) [IsNoetherianRing D]
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hxpow : ∀ i, ∃ M : ℕ, logVertexX x Y e N nY nE i ^ M ∈
      Ideal.span (Set.range (Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE))))
    [(logVertexIdeal x Y e N nY nE).IsPrime] :
    (logVertexIdeal x Y e N nY nE).height ≤ ((1 + (f + (a + s)) : ℕ) : ℕ∞) := by
  have : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE) :=
    Algebra.FiniteType.adjoin_of_finite
      ((((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
        (Set.finite_range _))
  have : IsNoetherianRing (logVertexAlgebra x Y e N nY nE) := Algebra.FiniteType.isNoetherianRing D _
  let h : Fin 1 ⊕ (Fin f ⊕ (Fin a ⊕ Fin s)) → logVertexAlgebra x Y e N nY nE :=
    Sum.elim (fun _ => logVertexT x Y e N nY nE) (Sum.elim (fun k => algebraMap D _ (u k))
      (Sum.elim (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE)))
  let G : Finset (logVertexAlgebra x Y e N nY nE) := Finset.univ.image h
  have hmemG : ∀ t, h t ∈ Ideal.span (G : Set (logVertexAlgebra x Y e N nY nE)) := fun t =>
    Ideal.subset_span (by simp [G])
  have hu : ∀ k, u k ∈ maximalIdeal D := fun k =>
    hspan ▸ Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
  have hzG : Ideal.span (Set.range (Fin.append (logVertexY x Y e N nY nE)
      (logVertexE x Y e N nY nE))) ≤ Ideal.span (G : Set (logVertexAlgebra x Y e N nY nE)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact hmemG (Sum.inr (Sum.inr (Sum.inl j)))
    | right j =>
      rw [Fin.append_right]
      exact hmemG (Sum.inr (Sum.inr (Sum.inr j)))
  have hrad : (Ideal.span (G : Set (logVertexAlgebra x Y e N nY nE))).radical =
      logVertexIdeal x Y e N nY nE := by
    apply le_antisymm
    · rw [Ideal.IsPrime.radical_le_iff inferInstance, Ideal.span_le]
      intro g hg
      simp only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hg
      obtain ⟨t, rfl⟩ := hg
      rcases t with t | t | t | t
      · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl))))
      · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hu t))
      · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inr ⟨t, rfl⟩)))
      · exact Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨t, rfl⟩))
    · have hX : ∀ i, logVertexX x Y e N nY nE i ∈
          (Ideal.span (G : Set (logVertexAlgebra x Y e N nY nE))).radical := by
        intro i
        obtain ⟨M, hM⟩ := hxpow i
        exact ⟨M, hzG hM⟩
      apply sup_le
      · rw [Ideal.map_le_iff_le_comap, ← hspan, Ideal.span_le]
        rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
        · rw [SetLike.mem_coe, Ideal.mem_comap, logDropDim_alg_x]
          exact Ideal.mul_mem_right _ _ (hX i)
        · rw [SetLike.mem_coe, Ideal.mem_comap, logDropDim_alg_y]
          exact Ideal.mul_mem_right _ _ (Ideal.le_radical (hmemG (Sum.inr (Sum.inr (Sum.inl j)))))
        · rw [SetLike.mem_coe, Ideal.mem_comap]
          exact Ideal.le_radical (hmemG (Sum.inr (Sum.inl k)))
        · rw [SetLike.mem_coe, Ideal.mem_comap, logDropDim_alg_e]
          exact Ideal.mul_mem_right _ _ (Ideal.le_radical (hmemG (Sum.inr (Sum.inr (Sum.inr j)))))
      · rw [Ideal.span_le]
        rintro g (((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          exact Ideal.le_radical (hmemG (Sum.inl 0))
        · exact hX i
        · exact Ideal.le_radical (hmemG (Sum.inr (Sum.inr (Sum.inl j))))
        · exact Ideal.le_radical (hmemG (Sum.inr (Sum.inr (Sum.inr j))))
  have hmin : logVertexIdeal x Y e N nY nE ∈
      (Ideal.span (G : Set (logVertexAlgebra x Y e N nY nE))).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  refine le_trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin) ?_
  have hc : G.card ≤ 1 + (f + (a + s)) := by
    refine le_trans Finset.card_image_le ?_
    simp
  exact_mod_cast hc

end DropFactsDim4

section DropFacts

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

theorem logDrop_ringKrullDim (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    ringKrullDim (logDropRing x Y e N nY nE) = ringKrullDim D + 1 := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  obtain ⟨hspan, hdim, -, -, -⟩ := hS.lift
  have hm : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => hspan ▸ Ideal.subset_span hz
  have hx : ∀ i, x i ∈ maximalIdeal D := fun i => hm _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ j, Y j ∈ maximalIdeal D := fun j => hm _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have he : ∀ j, e j ∈ maximalIdeal D := fun j => hm _ (Or.inr ⟨j, rfl⟩)
  have hN := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlev : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) ((N : ℕ) : ℝ) := by
    intro i
    have h1 := hS.mem.2 i
    have hw : (fun k => ((Fin.append nY nE k : ℕ) : ℝ)) = (N : ℝ) •
        Fin.append (fun j => (w j : ℝ)) (fun j => (logEpStar D e g g j : ℝ)) := by
      funext k
      induction k using Fin.addCases with
      | left j =>
        rw [Pi.smul_apply, Fin.append_left, Fin.append_left, hS.w_eq j, smul_eq_mul]
        push_cast
        field_simp
      | right j =>
        rw [Pi.smul_apply, Fin.append_right, Fin.append_right, hS.ep_eq j, smul_eq_mul]
        push_cast
        field_simp
    rw [hw, valuativeLevel_smul_weights _ _ _ hNr, div_self hNr.ne']
    exact h1
  have hup := logDropDim_height_le x Y e N nY nE u hspan
    (fun i => logDropDim_x_pow_mem x Y e N nY nE hN i (hlev i))
  have hlow := logDropDim_height_ge x Y e N nY nE hx hY he
  have hmD : ((maximalIdeal D).height : WithBot ℕ∞) = ((a + f + s : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim]
  have hmD' : (maximalIdeal D).height = ((a + f + s : ℕ) : ℕ∞) := by exact_mod_cast hmD
  have hV : (logVertexIdeal x Y e N nY nE).height = ((a + f + s + 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · refine le_trans hup (le_of_eq ?_)
      congr 1
      ring
    · rw [hmD'] at hlow
      exact_mod_cast hlow
  have hc := LargeCharacteristic.Excellent.completionFacts_ringKrullDim
    (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
  rw [show ringKrullDim (logDropRing x Y e N nY nE) =
      ringKrullDim (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) from hc,
    IsLocalization.AtPrime.ringKrullDim_eq_height (logVertexIdeal x Y e N nY nE), hV, hdim]
  norm_cast

theorem logDrop_logInv1 (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2)) :
    logInv1 (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g = logInv1 D e g := by
  have hdim1 := logDrop_ringKrullDim hS hG
  have hdim : ringKrullDim (logDropRing x Y e N nY nE) = ((a + f + (s + 1) : ℕ) : WithBot ℕ∞) := by
    rw [hdim1, hS.lift.2.1]
    push_cast
    rw [add_assoc]
  obtain ⟨hnt, -⟩ := logStratum_isClassDD hG
  have hup := logStratum_inv_le_psi g (hS.good _ hG.le_residueChar) hG (logDropLevel_span_eq hS)
    hdim hS.lift.2.2.1 (logDropLevel_x_mem hS)
  rw [hS.lift.2.2.2.1] at hup
  exact le_antisymm hup (logDropInv_le hS hG hdim)

theorem logDrop_cone_bridge (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    {m'' a'' f'' : ℕ} {x'' : Fin m'' → logDropRing x Y e N nY nE}
    {Y'' : Fin a'' → logDropRing x Y e N nY nE} {u'' : Fin f'' → logDropRing x Y e N nY nE}
    {w'' : Fin a'' → ℚ}
    (hL'' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      x'' Y'' u'' w'')
    {ε : Fin (s + 1) → ℝ}
    (hε : ε ∈ logOmega (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
      x'' Y'' w'') :
    ∃ (x₁ : Fin m → D) (Y₁ : Fin a → D),
      IsLogConeSetting (e := e) g p₀ (d + 2) x₁ Y₁ u w N nY nE ∧
      ∃ _ : IsDomain (logConeBase x₁ Y₁ e N nY nE),
        ∀ F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x₁ Y₁ e N nY nE)) (Fin m),
          IsLogConeSystem x₁ Y₁ e N nY nE F →
          ∀ i l, 1 ≤ l → l ≤ F.deg →
            (F.f i).coeff (F.deg - l) ∈ logTermSpan x₁ Y₁ e w N nY nE (fun j => ε j.succ) l := by
  have := logDropBridge_isLocalRing hS
  obtain ⟨π, hπs, hπ, hπk⟩ := logDropBridge_coneMap hS hG
  have hdim := logDrop_ringKrullDim hS hG
  obtain ⟨hL₁, hε₁⟩ := logDropBridge_induced hS hG π hπs hπ hπk hdim hL'' hε
  have hinv : logInv1 (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) g =
      logInv1 D e g := by
    rw [← hL₁.2.2.2.1, hL''.2.2.2.1, logDrop_logInv1 hS hG]
  obtain ⟨xc, Yc, hxc, hYc, hxe, hYe, hΩ⟩ := logDropBridge_homogeneous hS hinv hL₁ hε₁
  obtain ⟨x₁, Y₁, hset₁, hdom₁, hlev₁⟩ :=
    logDropBridge_lift hS xc Yc hxc hYc hxe hYe hε₁.1 hΩ.2
  exact ⟨x₁, Y₁, hset₁, hdom₁, fun F hF i l hl hlμ =>
    logDropBridge_terms hset₁ hε₁.1 hlev₁ F hF i l hl hlμ⟩

end DropFacts

end LargeCharacteristic.Mixed

end
