import LargeCharacteristic.Stage.GeneralStep

noncomputable section

namespace LargeCharacteristic

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

private theorem plusQuotient_coe_plusT :
    ((D.plusT : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Pi.single (Fin.last r) 1) 1 := rfl

private theorem plusQuotient_coe_toPlus (M j : ℕ) (hM : 1 ≤ M) (x : (D.next M j hM).algebra) :
    ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1)) := rfl

private theorem plusQuotient_degreeMap_apply (w : Fin (r + 1) → ℤ) :
    D.degreeMap w = Fin.snoc (Fin.init w)
      ((D.nu : ℤ) * w (Fin.last r) - ∑ i, (D.eps i : ℤ) * Fin.init w i) := rfl

private theorem plusQuotient_mem_lattice_iff (v : Fin (r + 1) → ℤ) :
    v ∈ D.lattice ↔ (D.nu : ℤ) ∣ v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i := by
  rw [lattice, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w (Fin.last r), ?_⟩
    rw [plusQuotient_degreeMap_apply, Fin.snoc_last, Fin.init_snoc]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨Fin.snoc (Fin.init v) k, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [plusQuotient_degreeMap_apply, Fin.snoc_last, Fin.init_snoc, Fin.snoc_last]
      linarith
    · rw [plusQuotient_degreeMap_apply, Fin.snoc_castSucc, Fin.init_snoc]
      rfl

private theorem plusQuotient_degreeMap_injective : Function.Injective D.degreeMap := by
  intro v w h
  have h1 : Fin.init v = Fin.init w := by
    have h' := congrArg Fin.init h
    rwa [plusQuotient_degreeMap_apply, plusQuotient_degreeMap_apply, Fin.init_snoc,
      Fin.init_snoc] at h'
  have h2 := congrArg (fun u => u (Fin.last r)) h
  simp only [plusQuotient_degreeMap_apply, Fin.snoc_last, h1] at h2
  have hnu : (0 : ℤ) < D.nu := by have := D.one_le_nu; omega
  have h3 : v (Fin.last r) = w (Fin.last r) := by
    have h4 : (D.nu : ℤ) * (v (Fin.last r) - w (Fin.last r)) = 0 := by rw [mul_sub]; linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · omega
    · omega
  rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, h1, h3]

private theorem plusQuotient_toPlus_injective (M j : ℕ) (hM : 1 ≤ M) :
    Function.Injective (D.toPlus M j hM) := by
  intro x y h
  apply Subtype.ext
  have h' : ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)) = D.toPlus M j hM y :=
    congrArg Subtype.val h
  rw [plusQuotient_coe_toPlus, plusQuotient_coe_toPlus] at h'
  exact AddMonoidAlgebra.mapDomain_injective D.plusQuotient_degreeMap_injective h'

private theorem plusQuotient_toPlus_tau_last (M j : ℕ) (hM : 1 ≤ M) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) = D.plusT ^ D.nu := by
  apply Subtype.ext
  rw [plusQuotient_coe_toPlus, SubmonoidClass.coe_pow, plusQuotient_coe_plusT,
    AddMonoidAlgebra.single_pow, one_pow]
  show AddMonoidAlgebra.mapDomain D.degreeMap (AddMonoidAlgebra.single (Pi.single (Fin.last r) 1) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [plusQuotient_degreeMap_apply, Fin.init, Fin.castSucc_ne_last]
  · simp [plusQuotient_degreeMap_apply, Fin.init, Fin.castSucc_ne_last]

open Classical in

private def plusQuotientPart : Laurent R (r + 1) →+ Laurent R (r + 1) where
  toFun x := AddMonoidAlgebra.ofCoeff (x.coeff.filter (· ∈ D.lattice))
  map_zero' := by
    show AddMonoidAlgebra.ofCoeff ((0 : (Fin (r + 1) → ℤ) →₀ R).filter _) = 0
    rw [Finsupp.filter_zero]
    rfl
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.filter_add, AddMonoidAlgebra.ofCoeff_add]

open Classical in
private theorem plusQuotientPart_coeff (x : Laurent R (r + 1)) (v : Fin (r + 1) → ℤ) :
    (D.plusQuotientPart x).coeff v = if v ∈ D.lattice then x.coeff v else 0 :=
  Finsupp.filter_apply _ _ _

open Classical in
private theorem plusQuotientPart_single (v : Fin (r + 1) → ℤ) (a : R) :
    D.plusQuotientPart (AddMonoidAlgebra.single v a) =
      if v ∈ D.lattice then AddMonoidAlgebra.single v a else 0 := by
  show AddMonoidAlgebra.ofCoeff ((Finsupp.single v a).filter (· ∈ D.lattice)) = _
  split_ifs with h
  · rw [Finsupp.filter_single_of_pos _ h]
    rfl
  · rw [Finsupp.filter_single_of_neg _ h]
    rfl

private theorem plusQuotientPart_mul_single (x : Laurent R (r + 1)) {w : Fin (r + 1) → ℤ}
    (hw : w ∈ D.lattice) (b : R) :
    D.plusQuotientPart (x * AddMonoidAlgebra.single w b) =
      D.plusQuotientPart x * AddMonoidAlgebra.single w b := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single v a =>
    rw [AddMonoidAlgebra.single_mul_single, plusQuotientPart_single, plusQuotientPart_single]
    by_cases hv : v ∈ D.lattice
    · rw [if_pos (D.lattice.add_mem hv hw), if_pos hv, AddMonoidAlgebra.single_mul_single]
    · rw [if_neg (fun h => hv ((D.lattice.add_mem_cancel_right hw).1 h)), if_neg hv, zero_mul]

private theorem plusQuotientPart_mul (x y : Laurent R (r + 1))
    (hy : ∀ w ∈ y.coeff.support, w ∈ D.lattice) :
    D.plusQuotientPart (x * y) = D.plusQuotientPart x * y := by
  have hy' : y = ∑ w ∈ y.coeff.support, AddMonoidAlgebra.single w (y.coeff w) :=
    (AddMonoidAlgebra.sum_coeff_single y).symm
  rw [hy', Finset.mul_sum, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun w hw => D.plusQuotientPart_mul_single x (hy w hw) _

private theorem plusQuotientPart_idem (x : Laurent R (r + 1)) :
    D.plusQuotientPart (D.plusQuotientPart x) = D.plusQuotientPart x := by
  apply AddMonoidAlgebra.coeff_injective
  ext v
  by_cases h : v ∈ D.lattice <;> simp [plusQuotientPart_coeff, h]

private theorem plusQuotientPart_mem (x : D.plus) :
    D.plusQuotientPart (x : Laurent R (r + 1)) ∈ D.plus := by
  intro v
  rw [plusQuotientPart_coeff]
  split_ifs
  · exact x.2 v
  · exact Ideal.zero_mem _

private theorem plusQuotientPart_support (x : Laurent R (r + 1)) :
    ∀ v ∈ (D.plusQuotientPart x).coeff.support, v ∈ D.lattice := by
  intro v hv
  by_contra h
  rw [Finsupp.mem_support_iff, plusQuotientPart_coeff, if_neg h] at hv
  exact hv rfl

private theorem plusQuotient_toPlus_support (M j : ℕ) (hM : 1 ≤ M) (b : (D.next M j hM).algebra) :
    ∀ w ∈ ((D.toPlus M j hM b : D.plus) : Laurent R (r + 1)).coeff.support, w ∈ D.lattice := by
  classical
  intro w hw
  rw [plusQuotient_coe_toPlus, AddMonoidAlgebra.coeff_mapDomain] at hw
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  exact AddMonoidHom.mem_range.2 ⟨v, rfl⟩

private theorem plusQuotient_exists_toPlus (M j : ℕ) (hM : 1 ≤ M) (x : D.plus)
    (hx : ∀ v ∈ (x : Laurent R (r + 1)).coeff.support, v ∈ D.lattice) :
    ∃ b : (D.next M j hM).algebra, D.toPlus M j hM b = x := by
  refine ⟨⟨AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain D.degreeMap (x : Laurent R (r + 1)).coeff
    D.plusQuotient_degreeMap_injective.injOn), ?_⟩, ?_⟩
  · intro w
    show (Finsupp.comapDomain D.degreeMap _ _) w ∈ D.plusIdeal (D.degreeMap w)
    rw [Finsupp.comapDomain_apply]
    exact x.2 _
  · apply Subtype.ext
    rw [plusQuotient_coe_toPlus]
    show AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain D.degreeMap (Finsupp.comapDomain _ _ _)) = _
    rw [Finsupp.mapDomain_comapDomain _ D.plusQuotient_degreeMap_injective]
    intro v hv
    exact AddMonoidHom.mem_range.1 (hx v hv)

private def PlusQuotientHyp : Prop :=
  ∀ (x : st.algebra) (l : Fin r → ℤ) (i : ℤ), (x : Laurent R r).IsHomogeneousOfDegree l →
    x ∈ D.FF i → ∃ i' : ℤ, i ≤ i' ∧ i' < i + D.nu ∧
      (D.nu : ℤ) ∣ i' - ∑ k, (D.eps k : ℤ) * l k ∧ x ∈ D.FF i'

private theorem plusQuotient_mem_plusIdeal {v w : Fin (r + 1) → ℤ} {a : R}
    (ha : a ∈ D.plusIdeal v) (hinit : Fin.init w = Fin.init v)
    (hF : ∀ y : st.algebra, y ∈ D.FF (-v (Fin.last r)) →
      (y : Laurent R r) = AddMonoidAlgebra.single (Fin.init v) a → y ∈ D.FF (-w (Fin.last r))) :
    a ∈ D.plusIdeal w := by
  obtain ⟨haJ, haF⟩ := Ideal.mem_inf.1 ha
  obtain ⟨y, hy, hya⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 haF)
  refine Ideal.mem_inf.2 ⟨by rw [hinit]; exact haJ,
    Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨y, hF y hy hya, ?_⟩)⟩
  rw [hinit]
  exact hya

private theorem plusQuotient_init_add_single (v : Fin (r + 1) → ℤ) (c : ℤ) :
    Fin.init (v + c • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) = Fin.init v := by
  ext i
  simp [Fin.init, Fin.castSucc_ne_last]

private theorem plusQuotient_mem_plusIdeal_sub (hR1 : D.PlusQuotientHyp) {v : Fin (r + 1) → ℤ}
    (hv : v ∉ D.lattice) {a : R} (ha : a ∈ D.plusIdeal v) :
    a ∈ D.plusIdeal (v + (-1 : ℤ) • Pi.single (Fin.last r) 1) := by
  refine D.plusQuotient_mem_plusIdeal ha (plusQuotient_init_add_single v (-1)) fun y hy hya => ?_
  have hhom : (y : Laurent R r).IsHomogeneousOfDegree (Fin.init v) := by
    rw [hya]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  obtain ⟨i', hi1, -, hdvd, hyi⟩ := hR1 y (Fin.init v) _ hhom hy
  have hlast : -(v + (-1 : ℤ) • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) (Fin.last r) =
      -v (Fin.last r) + 1 := by
    simp
    ring
  rw [hlast]
  refine D.FF_antitone ?_ hyi
  by_contra hlt
  have hi : i' = -v (Fin.last r) := by omega
  apply hv
  rw [plusQuotient_mem_lattice_iff]
  have h2 : v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i =
      -(i' - ∑ k, (D.eps k : ℤ) * Fin.init v k) := by
    rw [hi]
    ring
  rw [h2]
  exact dvd_neg.2 hdvd

private theorem plusQuotient_mem_plusIdeal_shift (hR1 : D.PlusQuotientHyp)
    {v : Fin (r + 1) → ℤ} (hv : v + (1 : ℤ) • Pi.single (Fin.last r) 1 ∈ D.lattice) {a : R}
    (ha : a ∈ D.plusIdeal v) :
    a ∈ D.plusIdeal (v + (1 - (D.nu : ℤ)) • Pi.single (Fin.last r) 1) := by
  refine D.plusQuotient_mem_plusIdeal ha (plusQuotient_init_add_single v _) fun y hy hya => ?_
  have hhom : (y : Laurent R r).IsHomogeneousOfDegree (Fin.init v) := by
    rw [hya]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  obtain ⟨i', hi1, hi2, hdvd, hyi⟩ := hR1 y (Fin.init v) _ hhom hy
  rw [plusQuotient_mem_lattice_iff, plusQuotient_init_add_single] at hv
  have hv' : (D.nu : ℤ) ∣ v (Fin.last r) + 1 + ∑ i, (D.eps i : ℤ) * Fin.init v i := by
    simpa using hv
  have hsum : (D.nu : ℤ) ∣ i' + v (Fin.last r) + 1 := by
    have h3 := dvd_add hdvd hv'
    have h4 : i' - ∑ k, (D.eps k : ℤ) * Fin.init v k +
        (v (Fin.last r) + 1 + ∑ i, (D.eps i : ℤ) * Fin.init v i) = i' + v (Fin.last r) + 1 := by
      ring
    rwa [h4] at h3
  have hle := Int.le_of_dvd (by omega) hsum
  have hlast : -(v + (1 - (D.nu : ℤ)) • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) (Fin.last r) =
      i' := by
    simp
    omega
  rw [hlast]
  exact hyi

private theorem plusQuotient_sub_part (hR1 : D.PlusQuotientHyp) (x : D.plus) :
    ∃ z : D.plus, (x : Laurent R (r + 1)) - D.plusQuotientPart x =
      ((D.plusT * z : D.plus) : Laurent R (r + 1)) := by
  classical
  refine ⟨∑ v ∈ (x : Laurent R (r + 1)).coeff.support, if h : v ∈ D.lattice then 0 else
    ⟨AddMonoidAlgebra.single (v + (-1 : ℤ) • Pi.single (Fin.last r) 1) ((x : Laurent R (r + 1)).coeff v),
      (D.plusStage 1 0 le_rfl).monomial_mem_algebra
        (D.plusQuotient_mem_plusIdeal_sub hR1 h (x.2 v))⟩, ?_⟩
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (x : Laurent R (r + 1)), Finsupp.sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [plusQuotientPart_single]
  by_cases h : v ∈ D.lattice
  · rw [if_pos h, dif_pos h, sub_self, ZeroMemClass.coe_zero, mul_zero]
  · rw [if_neg h, dif_neg h, sub_zero]
    dsimp only
    rw [plusQuotient_coe_plusT, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem plusQuotient_part_mul_T (hR1 : D.PlusQuotientHyp) (c : D.plus) :
    ∃ z : D.plus, D.plusQuotientPart ((D.plusT * c : D.plus) : Laurent R (r + 1)) =
      ((D.plusT ^ D.nu * z : D.plus) : Laurent R (r + 1)) := by
  classical
  refine ⟨∑ v ∈ (c : Laurent R (r + 1)).coeff.support,
    if h : v + (1 : ℤ) • Pi.single (Fin.last r) 1 ∈ D.lattice then
      ⟨AddMonoidAlgebra.single (v + (1 - (D.nu : ℤ)) • Pi.single (Fin.last r) 1)
        ((c : Laurent R (r + 1)).coeff v),
        (D.plusStage 1 0 le_rfl).monomial_mem_algebra
          (D.plusQuotient_mem_plusIdeal_shift hR1 h (c.2 v))⟩ else 0, ?_⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (c : Laurent R (r + 1)), Finsupp.sum,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hev : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) + v =
      v + (1 : ℤ) • Pi.single (Fin.last r) 1 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [plusQuotient_coe_plusT, AddMonoidAlgebra.single_mul_single, one_mul, hev,
    plusQuotientPart_single]
  by_cases h : v + (1 : ℤ) • Pi.single (Fin.last r) 1 ∈ D.lattice
  · rw [if_pos h, dif_pos h]
    dsimp only
    rw [SubmonoidClass.coe_pow, plusQuotient_coe_plusT, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul]
    ring
  · rw [if_neg h, dif_neg h, ZeroMemClass.coe_zero, mul_zero]

private theorem plusQuotient_exists_sub_mem (hR1 : D.PlusQuotientHyp) (M j : ℕ) (hM : 1 ≤ M)
    (x : D.plus) : ∃ b : (D.next M j hM).algebra,
      x - D.toPlus M j hM b ∈ Ideal.span {D.plusT} := by
  obtain ⟨z, hz⟩ := D.plusQuotient_sub_part hR1 x
  obtain ⟨b, hb⟩ := D.plusQuotient_exists_toPlus M j hM ⟨_, D.plusQuotientPart_mem x⟩
    (D.plusQuotientPart_support _)
  refine ⟨b, Ideal.mem_span_singleton'.2 ⟨z, ?_⟩⟩
  rw [hb]
  apply Subtype.ext
  rw [Subalgebra.coe_mul] at hz
  rw [Subalgebra.coe_mul, AddSubgroupClass.coe_sub, mul_comm, ← hz]

private theorem plusQuotient_exists_mul_eq (hR1 : D.PlusQuotientHyp) (M j : ℕ) (hM : 1 ≤ M)
    (w : D.plus) (b : (D.next M j hM).algebra) (c : D.plus)
    (hwb : w * D.toPlus M j hM b = D.plusT * c) :
    ∃ a₀ y : (D.next M j hM).algebra, w - D.toPlus M j hM a₀ ∈ Ideal.span {D.plusT} ∧
      a₀ * b = (D.next M j hM).tauElem (Fin.last r) * y := by
  obtain ⟨z', hz'⟩ := D.plusQuotient_sub_part hR1 w
  obtain ⟨a₀, ha₀⟩ := D.plusQuotient_exists_toPlus M j hM ⟨_, D.plusQuotientPart_mem w⟩
    (D.plusQuotientPart_support _)
  obtain ⟨z, hz⟩ := D.plusQuotient_part_mul_T hR1 c
  obtain ⟨y, hy⟩ := D.plusQuotient_exists_toPlus M j hM ⟨_, D.plusQuotientPart_mem z⟩
    (D.plusQuotientPart_support _)
  refine ⟨a₀, y, ?_, ?_⟩
  · refine Ideal.mem_span_singleton'.2 ⟨z', ?_⟩
    rw [ha₀]
    apply Subtype.ext
    rw [Subalgebra.coe_mul] at hz'
    rw [Subalgebra.coe_mul, AddSubgroupClass.coe_sub, mul_comm, ← hz']
  · apply D.plusQuotient_toPlus_injective M j hM
    apply Subtype.ext
    have ha₀' : ((D.toPlus M j hM a₀ : D.plus) : Laurent R (r + 1)) = D.plusQuotientPart w :=
      congrArg Subtype.val ha₀
    have hy' : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) = D.plusQuotientPart z :=
      congrArg Subtype.val hy
    have hTnu : ((D.plusT ^ D.nu : D.plus) : Laurent R (r + 1)) =
        D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) := by
      rw [D.plusQuotient_toPlus_tau_last M j hM]
    rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ha₀', hy', ← hTnu,
      ← D.plusQuotientPart_mul _ _ (D.plusQuotient_toPlus_support M j hM b), ← Subalgebra.coe_mul,
      hwb, ← D.plusQuotientPart_idem, hz, Subalgebra.coe_mul, mul_comm,
      D.plusQuotientPart_mul _ _ (by rw [hTnu]; exact D.plusQuotient_toPlus_support M j hM _),
      mul_comm]

private theorem plusQuotient_mk_eq {S : Type*} [CommRing S] (P : Ideal S) [P.IsPrime]
    (I : Ideal (Localization.AtPrime P)) (p : Localization.AtPrime P) (x x' s' : S)
    (s : P.primeCompl) (hp : p * algebraMap S _ s' = algebraMap S _ x')
    (hx : Ideal.Quotient.mk I (algebraMap S _ x) = Ideal.Quotient.mk I (algebraMap S _ x'))
    (hs : Ideal.Quotient.mk I (algebraMap S _ (s : S)) = Ideal.Quotient.mk I (algebraMap S _ s')) :
    Ideal.Quotient.mk I p = Ideal.Quotient.mk I (IsLocalization.mk' _ x s) := by
  have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S (Localization.AtPrime P) (s : S))) :=
    (IsLocalization.map_units _ s).map _
  apply hunit.mul_right_cancel
  calc Ideal.Quotient.mk I p * Ideal.Quotient.mk I (algebraMap S _ (s : S))
      = Ideal.Quotient.mk I p * Ideal.Quotient.mk I (algebraMap S _ s') := by rw [hs]
    _ = Ideal.Quotient.mk I (algebraMap S _ x') := by rw [← map_mul, hp]
    _ = Ideal.Quotient.mk I (algebraMap S _ x) := hx.symm
    _ = _ := by rw [← map_mul, IsLocalization.mk'_spec]

private theorem plusQuotient_bijective {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A}
    {J : Ideal B} (ψ : A ⧸ I →+* B ⧸ J) (h1 : ∀ a, ψ (Ideal.Quotient.mk I a) = 0 → a ∈ I)
    (h2 : ∀ b, ∃ a, ψ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J b) :
    Function.Bijective ψ := by
  refine ⟨(injective_iff_map_eq_zero ψ).2 fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h1 a hz)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := h2 b
    exact ⟨_, ha⟩

set_option maxHeartbeats 1000000 in

theorem plusQuotient_exists_quotientEquiv
    (hR1 : ∀ (x : st.algebra) (l : Fin r → ℤ) (i : ℤ), (x : Laurent R r).IsHomogeneousOfDegree l →
      x ∈ D.FF i → ∃ i' : ℤ, i ≤ i' ∧ i' < i + D.nu ∧
        (D.nu : ℤ) ∣ i' - ∑ k, (D.eps k : ℤ) * l k ∧ x ∈ D.FF i')
    (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime] (hT : D.plusT ∈ qp) :
    ∃ φ : (Localization.AtPrime (qp.comap (D.toPlus M j hM)) ⧸
        Ideal.span {(algebraMap (D.next M j hM).algebra
          (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
          ((D.next M j hM).tauElem (Fin.last r)))}) ≃+*
      (Localization.AtPrime qp ⧸ Ideal.span {(algebraMap D.plus (Localization.AtPrime qp) D.plusT)}),
      ∀ x : (D.next M j hM).algebra,
        φ (Ideal.Quotient.mk _ (algebraMap (D.next M j hM).algebra
            (Localization.AtPrime (qp.comap (D.toPlus M j hM))) x)) =
          Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp) (D.toPlus M j hM x)) := by
  classical
  have hR : D.PlusQuotientHyp := hR1
  generalize hIS : Ideal.span {(algebraMap (D.next M j hM).algebra
    (Localization.AtPrime (qp.comap (D.toPlus M j hM))) ((D.next M j hM).tauElem (Fin.last r)))} = IS
  generalize hIT : Ideal.span {(algebraMap D.plus (Localization.AtPrime qp) D.plusT)} = IT
  have hSIS : algebraMap (D.next M j hM).algebra (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
      ((D.next M j hM).tauElem (Fin.last r)) ∈ IS := hIS ▸ Ideal.mem_span_singleton_self _
  have hTIT : algebraMap D.plus (Localization.AtPrime qp) D.plusT ∈ IT :=
    hIT ▸ Ideal.mem_span_singleton_self _
  let f : Localization.AtPrime (qp.comap (D.toPlus M j hM)) →+* Localization.AtPrime qp :=
    Localization.localRingHom (qp.comap (D.toPlus M j hM)) qp (D.toPlus M j hM : (D.next M j hM).algebra →+* D.plus)
      (Ideal.comap_coe _ _).symm
  have hf : ∀ x, f (algebraMap (D.next M j hM).algebra _ x) =
      algebraMap D.plus (Localization.AtPrime qp) (D.toPlus M j hM x) :=
    fun x => Localization.localRingHom_to_map _ _ _ _ x
  let g := (Ideal.Quotient.mk IT).comp f
  have hgS : g (algebraMap _ _ ((D.next M j hM).tauElem (Fin.last r))) = 0 := by
    have h1 : f (algebraMap _ _ ((D.next M j hM).tauElem (Fin.last r))) =
        algebraMap D.plus (Localization.AtPrime qp) D.plusT ^ D.nu :=
      (hf _).trans ((congrArg (algebraMap D.plus (Localization.AtPrime qp))
        (D.plusQuotient_toPlus_tau_last M j hM)).trans (map_pow _ _ _))
    show Ideal.Quotient.mk IT (f (algebraMap _ _ ((D.next M j hM).tauElem (Fin.last r)))) = 0
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.pow_mem_of_mem _ hTIT _ (by have := D.one_le_nu; omega))
  have hker : ∀ a ∈ IS, g a = 0 := by
    intro a ha
    rw [← hIS] at ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hgS, mul_zero]
  let ψ := Ideal.Quotient.lift IS g hker
  have hψ : ∀ x, ψ (Ideal.Quotient.mk _ (algebraMap (D.next M j hM).algebra
      (Localization.AtPrime (qp.comap (D.toPlus M j hM))) x)) =
      Ideal.Quotient.mk IT (algebraMap D.plus _ (D.toPlus M j hM x)) := by
    intro x
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, hf]
  have hspan : Ideal.span {D.plusT} ≤ qp := (Ideal.span_singleton_le_iff_mem _).2 hT
  have hmapT : ∀ x : D.plus, x ∈ Ideal.span {D.plusT} →
      algebraMap D.plus (Localization.AtPrime qp) x ∈ IT := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hTIT
  refine ⟨RingEquiv.ofBijective ψ (plusQuotient_bijective ψ ?_ ?_), hψ⟩
  · intro a ha
    rw [Ideal.Quotient.lift_mk] at ha
    have ha' : f a ∈ IT := Ideal.Quotient.eq_zero_iff_mem.1 ha
    obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.mk'_surjective (qp.comap (D.toPlus M j hM)).primeCompl a
    dsimp only at hbu
    subst hbu
    have hspec := congrArg f (IsLocalization.mk'_spec
      (Localization.AtPrime (qp.comap (D.toPlus M j hM))) b u)
    rw [map_mul, hf, hf] at hspec
    have hb : algebraMap D.plus (Localization.AtPrime qp) (D.toPlus M j hM b) ∈ IT :=
      hspec ▸ Ideal.mul_mem_right _ _ ha'
    rw [← hIT] at hb
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hb
    obtain ⟨⟨c, w⟩, hcw⟩ := IsLocalization.mk'_surjective qp.primeCompl c'
    dsimp only at hcw
    subst hcw
    have e : algebraMap D.plus (Localization.AtPrime qp) (D.toPlus M j hM b * w) =
        algebraMap D.plus (Localization.AtPrime qp) (c * D.plusT) := by
      rw [map_mul, map_mul, ← hc', mul_right_comm, IsLocalization.mk'_spec]
    obtain ⟨v, hv⟩ := IsLocalization.exists_of_eq (M := qp.primeCompl) e
    have key : ((v : D.plus) * w) * D.toPlus M j hM b = D.plusT * ((v : D.plus) * c) := by
      linear_combination hv
    obtain ⟨a₀, y, hsub, hmul⟩ := D.plusQuotient_exists_mul_eq hR M j hM _ b _ key
    have ha₀ : a₀ ∈ (qp.comap (D.toPlus M j hM)).primeCompl := by
      intro ha
      have h1 : (v : D.plus) * w - D.toPlus M j hM a₀ + D.toPlus M j hM a₀ ∈ qp :=
        qp.add_mem (hspan hsub) ha
      rw [sub_add_cancel] at h1
      rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h2 | h2
      · exact v.2 h2
      · exact w.2 h2
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨U, hU⟩ := IsLocalization.map_units (Localization.AtPrime (qp.comap (D.toPlus M j hM)))
      (⟨a₀, ha₀⟩ : (qp.comap (D.toPlus M j hM)).primeCompl)
    have hmul' := congrArg (algebraMap (D.next M j hM).algebra
      (Localization.AtPrime (qp.comap (D.toPlus M j hM)))) hmul
    rw [map_mul, map_mul] at hmul'
    have hb' : algebraMap _ (Localization.AtPrime (qp.comap (D.toPlus M j hM))) b =
        ↑U⁻¹ * (algebraMap _ _ ((D.next M j hM).tauElem (Fin.last r)) * algebraMap _ _ y) := by
      rw [← hmul', ← mul_assoc]
      dsimp only at hU
      rw [← hU, Units.inv_mul, one_mul]
    rw [hb']
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hSIS)
  · intro z0
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective qp.primeCompl z0
    dsimp only at hxs
    subst hxs
    obtain ⟨bx, hbx⟩ := D.plusQuotient_exists_sub_mem hR M j hM x
    obtain ⟨bs, hbs⟩ := D.plusQuotient_exists_sub_mem hR M j hM s
    have hbs' : bs ∈ (qp.comap (D.toPlus M j hM)).primeCompl := by
      intro h
      have h1 : (s : D.plus) - D.toPlus M j hM bs + D.toPlus M j hM bs ∈ qp :=
        qp.add_mem (hspan hbs) h
      rw [sub_add_cancel] at h1
      exact s.2 h1
    refine ⟨IsLocalization.mk' _ bx ⟨bs, hbs'⟩, ?_⟩
    rw [Ideal.Quotient.lift_mk]
    show Ideal.Quotient.mk IT (f _) = _
    have hspec := congrArg f (IsLocalization.mk'_spec
      (Localization.AtPrime (qp.comap (D.toPlus M j hM))) bx ⟨bs, hbs'⟩)
    rw [map_mul, hf, hf] at hspec
    refine plusQuotient_mk_eq qp IT _ x (D.toPlus M j hM bx) (D.toPlus M j hM bs) s hspec ?_ ?_
    · refine Ideal.Quotient.eq.2 ?_
      rw [← RingHom.map_sub]
      exact hmapT _ hbx
    · refine Ideal.Quotient.eq.2 ?_
      rw [← RingHom.map_sub]
      exact hmapT _ hbs

end StageFiltration

end AffineStage

end LargeCharacteristic

end
