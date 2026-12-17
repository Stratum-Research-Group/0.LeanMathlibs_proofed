import LargeCharacteristic.Stage.LevelShift

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

theorem levelSucc_monomial_mem {st : AffineStage R r} {l : Fin r → ℤ} {a : R} (h : a ∈ st.J l) :
    Laurent.monomial l a ∈ st.algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm
  · subst hm
    exact h
  · exact Ideal.zero_mem _

theorem levelSucc_eq_sum_component (x : Laurent R r) :
    x = ∑ l ∈ x.coeff.support, Laurent.component x l := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_sum]
  ext m
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finset.sum_apply']
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hm
    simp only [Finsupp.mem_support_iff, not_not] at hm
    simp [hm]

theorem levelEmbed_injective (e : Fin r → ℕ) : Function.Injective (levelEmbed e) := by
  intro a b h
  have h' := congrArg Fin.init h
  simpa [levelEmbed] using h'

theorem levelShift_snoc_sub_snoc (l m : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc l a : Fin (r + 1) → ℤ) - Fin.snoc m b = Fin.snoc (l - m) (a - b) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem levelShift_coeff (e : Fin r → ℕ) (i : ℤ) (x : Laurent R r) (l : Fin r → ℤ) (c : ℤ) :
    (levelShift e i x).coeff (Fin.snoc l c) = if c = ∑ j, (e j : ℤ) * l j - i then x.coeff l else 0 := by
  classical
  rw [levelShift, Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    ← sub_eq_add_neg, levelShift_snoc_sub_snoc, sub_zero, sub_neg_eq_add]
  split_ifs with hc
  · have : (Fin.snoc l (c + i) : Fin (r + 1) → ℤ) = levelEmbed e l := by
      rw [hc, sub_add_cancel]
      rfl
    rw [this, Finsupp.mapDomain_apply_of_injective (levelEmbed_injective e)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have h1 := congrArg Fin.init hm
    have h2 := congrArg (fun v => v (Fin.last r)) hm
    simp only [levelEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init_snoc, Fin.snoc_last] at h1 h2
    subst h1
    omega

section Successor

variable {st : AffineStage R r} {FF : ℤ → Ideal st.algebra} {e : Fin r → ℕ}
  {st' : AffineStage R (r + 1)}

theorem levelSucc_J_le (hst' : IsLevelSuccessor st FF e st') (l : Fin r → ℤ) (c : ℤ) :
    st'.J (Fin.snoc l c) ≤ st.J l := by
  intro a ha
  obtain ⟨h, -⟩ := (hst' l c a).1 ha
  simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using h l

theorem levelShift_mem (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) {i : ℤ} {x : st.algebra} (hx : x ∈ FF i) :
    levelShift e i (x : Laurent R r) ∈ st'.algebra := by
  rw [levelSucc_eq_sum_component (x : Laurent R r), levelShift_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  have hc : Laurent.component (x : Laurent R r) l ∈ st.algebra := st.algebra_isGraded _ x.2 l
  rw [Laurent.component, levelShift_monomial]
  apply levelSucc_monomial_mem
  refine (hst' l _ _).2 ⟨hc, ?_⟩
  rw [sub_sub_cancel]
  exact hhom i x hx l hc

def levelBase (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i))
    (h0 : FF 0 = ⊤) : st.algebra →ₐ[R] st'.algebra :=
  ((AddMonoidAlgebra.mapDomainAlgHom R R (levelEmbed e)).comp st.algebra.val).codRestrict st'.algebra
    (fun x => by
      have := levelShift_mem hst' hhom (i := 0) (x := x) (by rw [h0]; trivial)
      rwa [levelShift_zero] at this)

theorem levelBase_coe (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i))
    (h0 : FF 0 = ⊤) (x : st.algebra) :
    (levelBase hst' hhom h0 x : Laurent R (r + 1)) = levelShift e 0 (x : Laurent R r) := by
  rw [levelShift_zero]
  rfl

def levelElem (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i))
    {i : ℤ} (x : st.algebra) (hx : x ∈ FF i) : st'.algebra :=
  ⟨levelShift e i (x : Laurent R r), levelShift_mem hst' hhom hx⟩

theorem levelSucc_tau_last_coe :
    ((st'.tauElem (Fin.last r) : st'.algebra) : Laurent R (r + 1)) = levelT 1 :=
  (levelT_one).symm

theorem levelSucc_tau_last_pow_coe (k : ℕ) :
    ((st'.tauElem (Fin.last r) ^ k : st'.algebra) : Laurent R (r + 1)) = levelT k := by
  rw [SubmonoidClass.coe_pow, levelT_natCast_eq_pow]
  rfl

theorem levelElem_mul_tau_pow (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) {i : ℤ} (x : st.algebra) (hx : x ∈ FF i) (k : ℕ)
    (hx' : x ∈ FF (i - k)) :
    levelElem hst' hhom x hx * st'.tauElem (Fin.last r) ^ k = levelElem hst' hhom x hx' := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, levelSucc_tau_last_pow_coe]
  exact levelShift_mul_levelT e i k _

theorem levelBase_eq_levelElem_mul (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (x : st.algebra) (k : ℕ)
    (hx : x ∈ FF k) :
    levelBase hst' hhom h0 x = levelElem hst' hhom x hx * st'.tauElem (Fin.last r) ^ k := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, levelSucc_tau_last_pow_coe, levelBase_coe]
  change _ = levelShift e k _ * _
  rw [levelShift_mul_levelT, sub_self]

theorem levelSucc_eq_levelShift (hst' : IsLevelSuccessor st FF e st') {g' : st'.algebra}
    {l : Fin r → ℤ} {c : ℤ}
    (hg : (g' : Laurent R (r + 1)).IsHomogeneousOfDegree (Fin.snoc l c)) :
    ∃ h : Laurent.monomial l ((g' : Laurent R (r + 1)).coeff (Fin.snoc l c)) ∈ st.algebra,
      (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - c) ∧
      (g' : Laurent R (r + 1)) = levelShift e (∑ j, (e j : ℤ) * l j - c)
        (Laurent.monomial l ((g' : Laurent R (r + 1)).coeff (Fin.snoc l c))) := by
  obtain ⟨h, hF⟩ := (hst' l c _).1 (g'.2 (Fin.snoc l c))
  refine ⟨h, hF, ?_⟩
  rw [levelShift_monomial, sub_sub_cancel]
  exact eq_monomial_of_isHomogeneousOfDegree hg

theorem levelSucc_tau_castSucc_coe (j : Fin r) :
    ((st'.tauElem (Fin.castSucc j) : st'.algebra) : Laurent R (r + 1)) =
      levelShift e (e j) (Laurent.tau j) := by
  change Laurent.tau (Fin.castSucc j) = _
  rw [Laurent.tau, Laurent.tau, levelShift_monomial, levelShift_pi_single_castSucc]
  congr 2
  simp [Pi.single_apply]

theorem levelSucc_tau_mem (hst' : IsLevelSuccessor st FF e st') (j : Fin r) :
    st.tauElem j ∈ FF (e j) := by
  have hnn : (0 : Fin (r + 1) → ℤ) ≤ Fin.snoc (Pi.single j 1) 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · rcases eq_or_ne i j with rfl | h <;> simp [*]
  have h1 : (1 : R) ∈ st'.J (Fin.snoc (Pi.single j 1) 0) := by
    rw [st'.J_eq_top _ hnn]
    exact Submodule.mem_top
  obtain ⟨h, hF⟩ := (hst' _ _ _).1 h1
  have : ∑ k, (e k : ℤ) * (Pi.single j 1 : Fin r → ℤ) k - 0 = e j := by
    simp [Pi.single_apply]
  rw [this] at hF
  exact hF

section Prime

variable (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i))
  (h0 : FF 0 = ⊤)
include hst' hhom h0

theorem levelBase_comap_isHomogeneous {q' : Ideal st'.algebra} (hq' : IsHomogeneousIdealOf q') :
    IsHomogeneousIdealOf (q'.comap (levelBase hst' hhom h0)) := by
  intro x hx l hl
  rw [Ideal.mem_comap] at hx ⊢
  have hmem : Laurent.component ((levelBase hst' hhom h0 x : st'.algebra) : Laurent R (r + 1))
      (Fin.snoc l (∑ j, (e j : ℤ) * l j)) ∈ st'.algebra :=
    st'.algebra_isGraded _ (levelBase hst' hhom h0 x).2 _
  have hc := hq' _ hx _ hmem
  convert hc using 1
  apply Subtype.ext
  rw [levelBase_coe]
  change levelShift e 0 (Laurent.monomial l _) = Laurent.component _ _
  rw [levelShift_monomial, Laurent.component, levelBase_coe, levelShift_coeff, sub_zero, if_pos rfl]

theorem levelBase_comap_isGoodPrime (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [q'.IsPrime] (hq' : IsGoodPrime st'.lam q') :
    IsGoodPrime st.lam (q'.comap (levelBase hst' hhom h0)) := by
  obtain ⟨⟨a, hmem, ha⟩, -⟩ := (hgood q' ‹_›).1 hq'
  have haJ : a ∈ st.J st.lam := levelSucc_J_le hst' _ _ (by
    simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using
      hmem (Fin.snoc st.lam (∑ j, (e j : ℤ) * st.lam j)))
  refine ⟨⟨_, levelSucc_monomial_mem haJ⟩, Laurent.monomial_isHomogeneousOfDegree _ _, fun h => ha ?_⟩
  rw [Ideal.mem_comap] at h
  convert h using 1
  apply Subtype.ext
  rw [levelBase_coe]
  change _ = levelShift e 0 (Laurent.monomial _ _)
  rw [levelShift_monomial, sub_zero]

theorem levelBase_comap_isPoint (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [q'.IsPrime] (hq' : st'.IsPoint q') :
    st.IsPoint (q'.comap (levelBase hst' hhom h0)) :=
  ⟨inferInstance, levelBase_comap_isHomogeneous hst' hhom h0 hq'.2.1,
    levelBase_comap_isGoodPrime hst' hhom h0 hgood q' hq'.2.2⟩

end Prime

theorem levelSucc_exists_pos_level (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [q'.IsPrime] (hq' : IsGoodPrime st'.lam q') :
    ∃ (i : ℤ) (x : st.algebra) (hx : x ∈ FF i), 1 ≤ i ∧ (x : Laurent R r).IsHomogeneous ∧
      levelElem hst' hhom x hx ∉ q' := by
  obtain ⟨-, l, c, x, hx, hc, hxq⟩ := (hgood q' ‹_›).1 hq'
  obtain ⟨h, hF, heq⟩ := levelSucc_eq_levelShift hst' hx
  refine ⟨_, ⟨_, h⟩, hF, by omega, ⟨l, Laurent.monomial_isHomogeneousOfDegree _ _⟩, ?_⟩
  have : levelElem hst' hhom _ hF = x := Subtype.ext heq.symm
  rw [this]
  exact hxq

theorem levelBase_mem_of_tau_mem (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) {q' : Ideal st'.algebra}
    (hT : st'.tauElem (Fin.last r) ∈ q') (k : ℕ) (hk : 1 ≤ k) (x : st.algebra) (hx : x ∈ FF k) :
    levelBase hst' hhom h0 x ∈ q' := by
  rw [levelBase_eq_levelElem_mul hst' hhom h0 x k hx]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hT _ (by omega))

theorem levelBase_mem_iff_of_tau_notMem (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) {q' : Ideal st'.algebra} [q'.IsPrime]
    (hT : st'.tauElem (Fin.last r) ∉ q') (k : ℕ) (x : st.algebra) (hx : x ∈ FF k) :
    levelBase hst' hhom h0 x ∈ q' ↔ levelElem hst' hhom x hx ∈ q' := by
  rw [levelBase_eq_levelElem_mul hst' hhom h0 x k hx]
  constructor
  · intro h
    exact ((Ideal.IsPrime.mem_or_mem ‹_› h).resolve_right
      (fun h' => hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h')))
  · intro h
    exact Ideal.mul_mem_right _ _ h

end Successor

end LargeCharacteristic

end
