import LargeCharacteristic.Stage.GeneralStepPoints

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Stage

variable {X : Scheme.{u}} (st : Stage X)

structure Filtration where

  D : ∀ U : X.affineOpens, (st.affine U).StageFiltration

  N : ℕ

  nu : ℕ

  eps : Fin st.r → ℕ
  one_le_nu : 1 ≤ nu
  N_eq : ∀ U, (D U).N = N
  nu_eq : ∀ U, (D U).nu = nu
  eps_eq : ∀ U, (D U).eps = eps
  map_plusIdeal : ∀ (U : X.affineOpens) (f : Γ(X, U)) (v : Fin (st.r + 1) → ℤ),
    ((D U).plusIdeal v).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
      (D (X.affineBasicOpen f)).plusIdeal v

variable {st} in
theorem Filtration.degreeMap_eq (F : st.Filtration) (U V : X.affineOpens) :
    (F.D U).degreeMap = (F.D V).degreeMap := by
  ext v : 1
  simp only [AffineStage.StageFiltration.degreeMap, F.nu_eq, F.eps_eq]

variable {st} in

theorem Filtration.map_nextIdeal (F : st.Filtration) (U : X.affineOpens) (f : Γ(X, U))
    (v : Fin (st.r + 1) → ℤ) :
    ((F.D U).nextIdeal v).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
      (F.D (X.affineBasicOpen f)).nextIdeal v := by
  simp only [AffineStage.StageFiltration.nextIdeal]
  rw [F.map_plusIdeal, F.degreeMap_eq U (X.affineBasicOpen f)]

variable {st}

def next (F : st.Filtration) (M j : ℕ) (hM : 1 ≤ M) : Stage X where
  r := st.r + 1
  J v :=
    { ideal := fun U => (F.D U).nextIdeal v
      map_ideal_basicOpen := fun U f => F.map_nextIdeal U f v }
  J_eq_top v hv := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.ideal_top]
    exact (F.D U).nextIdeal_eq_top v hv
  J_mul v w U := (F.D U).nextIdeal_mul v w
  lam := Fin.snoc (((F.nu * M : ℕ) : ℤ) • st.lam) ((M : ℤ) * ∑ i, (F.eps i : ℤ) * st.lam i - j)
  lam_ne := by
    intro h
    have h' := congrArg Fin.init h
    rw [Fin.init_snoc] at h'
    have hnu := F.one_le_nu
    exact smul_ne_zero (by exact_mod_cast (show F.nu * M ≠ 0 by positivity)) st.lam_ne h'

theorem affine_next (F : st.Filtration) (M j : ℕ) (hM : 1 ≤ M) (U : X.affineOpens) :
    (st.next F M j hM).affine U = (F.D U).next M j hM := by
  have h1 := F.nu_eq U
  have h2 := F.eps_eq U
  simp only [Stage.affine, Stage.next, AffineStage.StageFiltration.next, h1, h2]

section LinkLocal

open AffineStage

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  {stA : AffineStage A n} {stB : AffineStage B n}

private theorem linkLocal_sum_component {C : Type*} [CommRing C] {m : ℕ} (x : Laurent C m) :
    x = ∑ l ∈ x.coeff.support, Laurent.monomial l (x.coeff l) := by
  classical
  rw [← AddMonoidAlgebra.coeff_inj]
  ext w
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hw : w ∈ x.coeff.support
  · rw [Finset.sum_eq_single w]
    · simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
    · intro b _ hb
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, hb]
    · intro h
      exact absurd hw h
  · rw [Finset.sum_eq_zero]
    · simpa using hw
    · intro b hb
      have : b ≠ w := fun h => hw (h ▸ hb)
      simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, this]

private def linkLocalMap (D : stA.StageFiltration) (E : stB.StageFiltration)
    (hDE : ∀ v, (D.plusIdeal v).map (algebraMap A B) = E.plusIdeal v) : D.plus →+* E.plus :=
  ((AddMonoidAlgebra.mapRingHom (Fin (n + 1) → ℤ) (algebraMap A B)).comp
    D.plus.val.toRingHom).codRestrict E.plus (by
      intro x v
      show ((AddMonoidAlgebra.mapRingHom (Fin (n + 1) → ℤ) (algebraMap A B))
        (x : Laurent A (n + 1))).coeff v ∈ E.plusIdeal v
      rw [AddMonoidAlgebra.coeff_mapRingHom, ← hDE]
      exact Ideal.mem_map_of_mem _ (x.2 v))

variable (D : stA.StageFiltration) (E : stB.StageFiltration)
  (hDE : ∀ v, (D.plusIdeal v).map (algebraMap A B) = E.plusIdeal v)

private theorem linkLocalMap_coe (x : D.plus) :
    ((linkLocalMap D E hDE x : E.plus) : Laurent B (n + 1)) =
      AddMonoidAlgebra.mapRingHom (Fin (n + 1) → ℤ) (algebraMap A B) (x : Laurent A (n + 1)) :=
  rfl

private theorem linkLocalMap_coeff (x : D.plus) (v : Fin (n + 1) → ℤ) :
    ((linkLocalMap D E hDE x : E.plus) : Laurent B (n + 1)).coeff v =
      algebraMap A B ((x : Laurent A (n + 1)).coeff v) := by
  rw [linkLocalMap_coe, AddMonoidAlgebra.coeff_mapRingHom]

private theorem linkLocalMap_algebraMap (c : A) :
    linkLocalMap D E hDE (algebraMap A D.plus c) = algebraMap B E.plus (algebraMap A B c) := by
  apply Subtype.ext
  rw [linkLocalMap_coe]
  show AddMonoidAlgebra.mapRingHom _ (algebraMap A B) (algebraMap A (Laurent A (n + 1)) c) =
    algebraMap B (Laurent B (n + 1)) (algebraMap A B c)
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.mapRingHom_single]

private theorem linkLocalMap_homogeneous {x : D.plus} {v : Fin (n + 1) → ℤ}
    (hx : (x : Laurent A (n + 1)).IsHomogeneousOfDegree v) :
    ((linkLocalMap D E hDE x : E.plus) : Laurent B (n + 1)).IsHomogeneousOfDegree v := by
  intro w hw
  rw [linkLocalMap_coeff, hx w hw, map_zero]

private theorem linkLocal_exists_homogeneous (g : A) (hl : IsLocalization.Away g B) (z : E.plus)
    {v : Fin (n + 1) → ℤ} (hz : (z : Laurent B (n + 1)).IsHomogeneousOfDegree v) :
    ∃ (y : D.plus) (k : ℕ), (y : Laurent A (n + 1)).IsHomogeneousOfDegree v ∧
      linkLocalMap D E hDE y = z * algebraMap B E.plus (algebraMap A B g) ^ k := by
  have := hl
  have hzc : (z : Laurent B (n + 1)).coeff v ∈ E.plusIdeal v := z.2 v
  rw [← hDE] at hzc
  obtain ⟨⟨a, m⟩, ham⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) B).1 hzc
  obtain ⟨k, hk⟩ := m.2
  have hk' : g ^ k = (m : A) := hk
  have ham' : (z : Laurent B (n + 1)).coeff v * algebraMap A B (m : A) = algebraMap A B (a : A) :=
    ham
  refine ⟨⟨Laurent.monomial v (a : A), (D.plusStage 1 0 le_rfl).monomial_mem_algebra a.2⟩, k,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
  apply Subtype.ext
  rw [linkLocalMap_coe, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
  conv_rhs => rw [eq_monomial_of_isHomogeneousOfDegree hz]
  change AddMonoidAlgebra.mapRingHom _ (algebraMap A B) (AddMonoidAlgebra.single v (a : A)) =
    AddMonoidAlgebra.single v _ * _
  rw [AddMonoidAlgebra.mapRingHom_single, ← map_pow, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, AddMonoidAlgebra.single_mul_single, add_zero, Algebra.algebraMap_self,
    RingHom.id_apply, ← map_pow, hk', ham']

private theorem linkLocal_exists_pow (g : A) (w : Laurent A (n + 1))
    (h : ∀ v, ∃ k : ℕ, g ^ k * w.coeff v = 0) :
    ∀ s : Finset (Fin (n + 1) → ℤ), ∃ N : ℕ, ∀ v ∈ s, g ^ N * w.coeff v = 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hk⟩ := h a
    refine ⟨k + N, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [pow_add, mul_comm (g ^ k) (g ^ N), mul_assoc, hk, mul_zero]
    · rw [pow_add, mul_assoc, hN v hv, mul_zero]

private theorem linkLocal_isLocalization (g : A) (hl : IsLocalization.Away g B) :
    letI := (linkLocalMap D E hDE).toAlgebra
    IsLocalization (Submonoid.powers (algebraMap A D.plus g)) E.plus := by
  classical
  letI := (linkLocalMap D E hDE).toAlgebra
  have := hl
  have hmap : ∀ y, algebraMap D.plus E.plus y = linkLocalMap D E hDE y := fun _ => rfl
  have hunit : IsUnit (algebraMap B E.plus (algebraMap A B g)) :=
    (IsLocalization.Away.algebraMap_isUnit g).map (algebraMap B E.plus)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [hmap, map_pow, linkLocalMap_algebraMap]
    exact hunit.pow k
  · intro z
    let P : E.plus → Prop := fun w => ∃ (y : D.plus) (k : ℕ),
      w * algebraMap B E.plus (algebraMap A B g) ^ k = linkLocalMap D E hDE y
    have hz : z = ∑ v ∈ (z : Laurent B (n + 1)).coeff.support,
        (⟨Laurent.component (z : Laurent B (n + 1)) v,
          (E.plusStage 1 0 le_rfl).algebra_isGraded _ z.2 v⟩ : E.plus) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact linkLocal_sum_component _
    have hP : P z := by
      rw [hz]
      refine Finset.sum_induction _ P ?_ ⟨0, 0, by simp⟩ ?_
      · rintro a b ⟨y₁, k₁, h₁⟩ ⟨y₂, k₂, h₂⟩
        refine ⟨y₁ * algebraMap A D.plus g ^ k₂ + y₂ * algebraMap A D.plus g ^ k₁, k₁ + k₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, linkLocalMap_algebraMap, ← h₁, ← h₂]
        ring
      · intro v _
        obtain ⟨y, k, -, hy⟩ := linkLocal_exists_homogeneous D E hDE g hl
          ⟨_, (E.plusStage 1 0 le_rfl).algebra_isGraded _ z.2 v⟩
          (Laurent.monomial_isHomogeneousOfDegree v ((z : Laurent B (n + 1)).coeff v))
        exact ⟨y, k, hy.symm⟩
    obtain ⟨y, k, hy⟩ := hP
    refine ⟨⟨y, ⟨algebraMap A D.plus g ^ k, k, rfl⟩⟩, ?_⟩
    show z * linkLocalMap D E hDE (algebraMap A D.plus g ^ k) = linkLocalMap D E hDE y
    rw [map_pow, linkLocalMap_algebraMap, hy]
  · intro x y hxy
    rw [hmap, hmap] at hxy
    set w : Laurent A (n + 1) := ((x - y : D.plus) : Laurent A (n + 1)) with hw
    have hzero : ∀ v, ∃ k : ℕ, g ^ k * w.coeff v = 0 := by
      intro v
      have h1 : algebraMap A B (w.coeff v) = 0 := by
        rw [hw, ← linkLocalMap_coeff D E hDE, map_sub, hxy, sub_self]
        rfl
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B _).1 h1
      exact ⟨k, hk⟩
    obtain ⟨N, hN⟩ := linkLocal_exists_pow g w hzero w.coeff.support
    have key : algebraMap A D.plus g ^ N * (x - y) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, ← hw, ← map_pow, Subalgebra.coe_algebraMap, ← Algebra.smul_def,
      ZeroMemClass.coe_zero, ← AddMonoidAlgebra.coeff_inj]
      ext v
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hv : v ∈ w.coeff.support
      · simpa using hN v hv
      · rw [Finsupp.notMem_support_iff.1 hv, mul_zero]
        simp
    refine ⟨⟨algebraMap A D.plus g ^ N, Submonoid.pow_mem _ (Submonoid.mem_powers _) N⟩, ?_⟩
    show algebraMap A D.plus g ^ N * x = algebraMap A D.plus g ^ N * y
    rw [← sub_eq_zero, ← mul_sub]
    exact key

include hDE in

private theorem linkLocal_up (g : A) (hl : IsLocalization.Away g B) (Q : Ideal D.plus)
    (hQ : Q.IsPrime) (hg : algebraMap A D.plus g ∉ Q) :
    ∃ Q' : Ideal E.plus, Q'.IsPrime ∧ degreeSet Q' = degreeSet Q := by
  classical
  letI := (linkLocalMap D E hDE).toAlgebra
  have hloc := linkLocal_isLocalization D E hDE g hl
  have := hl
  have hmap : ∀ y, algebraMap D.plus E.plus y = linkLocalMap D E hDE y := fun _ => rfl
  have hdisj : Disjoint (Submonoid.powers (algebraMap A D.plus g) : Set D.plus) (Q : Set D.plus) := by
    refine Set.disjoint_left.2 fun z hz hzQ => ?_
    obtain ⟨k, rfl⟩ := hz
    exact hg (hQ.mem_of_pow_mem k hzQ)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint _ E.plus Q hQ hdisj
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint
    (Submonoid.powers (algebraMap A D.plus g)) E.plus hQ hdisj
  refine ⟨Q.map (algebraMap D.plus E.plus), hP, ?_⟩
  ext v
  constructor
  · rintro ⟨z, hz, hzQ⟩
    obtain ⟨y, k, hy, hyz⟩ := linkLocal_exists_homogeneous D E hDE g hl z hz
    refine ⟨y, hy, fun hyQ => hzQ ?_⟩
    have h1 : z * algebraMap B E.plus (algebraMap A B g) ^ k ∈ Q.map (algebraMap D.plus E.plus) := by
      rw [← hyz, ← hmap]
      exact Ideal.mem_map_of_mem _ hyQ
    exact (Ideal.mul_unit_mem_iff_mem _
      (((IsLocalization.Away.algebraMap_isUnit g).map (algebraMap B E.plus)).pow k)).1 h1
  · rintro ⟨y, hy, hyQ⟩
    refine ⟨linkLocalMap D E hDE y, linkLocalMap_homogeneous D E hDE hy, fun h => hyQ ?_⟩
    rw [← hmap] at h
    have h' : y ∈ Ideal.under D.plus (Q.map (algebraMap D.plus E.plus)) := h
    rwa [hcomap] at h'

include hDE in

private theorem linkLocal_down (g : A) (hl : IsLocalization.Away g B) (Q' : Ideal E.plus)
    (hQ' : Q'.IsPrime) : ∃ Q : Ideal D.plus, Q.IsPrime ∧ degreeSet Q = degreeSet Q' := by
  classical
  have := hQ'
  have := hl
  refine ⟨Q'.comap (linkLocalMap D E hDE), Ideal.comap_isPrime _ _, ?_⟩
  ext v
  constructor
  · rintro ⟨y, hy, hyQ⟩
    exact ⟨linkLocalMap D E hDE y, linkLocalMap_homogeneous D E hDE hy, hyQ⟩
  · rintro ⟨z, hz, hzQ⟩
    obtain ⟨y, k, hy, hyz⟩ := linkLocal_exists_homogeneous D E hDE g hl z hz
    refine ⟨y, hy, fun hyQ => hzQ ?_⟩
    have h1 : z * algebraMap B E.plus (algebraMap A B g) ^ k ∈ Q' := by
      rw [← hyz]
      exact hyQ
    exact (Ideal.mul_unit_mem_iff_mem _
      (((IsLocalization.Away.algebraMap_isUnit g).map (algebraMap B E.plus)).pow k)).1 h1

end LinkLocal

private theorem linkLocal_good_comap_iff {R : Type*} [CommRing R] {m : ℕ} {sa : AffineStage R m}
    (D : sa.StageFiltration) (Q : Ideal D.plus) :
    IsGoodPrime sa.lam (Q.comap D.includeBase) ↔
      (Fin.snoc sa.lam 0 : Fin (m + 1) → ℤ) ∈ degreeSet Q := by
  classical
  constructor
  · rintro ⟨x, hx, hxQ⟩
    refine ⟨D.includeBase x, ?_, hxQ⟩
    show Laurent.IsHomogeneousOfDegree (AddMonoidAlgebra.mapDomain
      AffineStage.StageFiltration.baseDegree (x : Laurent R m) : Laurent R (m + 1)) _
    rw [eq_monomial_of_isHomogeneousOfDegree hx]
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  · rintro ⟨y, hy, hyQ⟩
    have hc : (y : Laurent R (m + 1)).coeff (Fin.snoc sa.lam 0) ∈ sa.J sa.lam := by
      have := (Ideal.mem_inf.1 (y.2 (Fin.snoc sa.lam 0))).1
      simpa using this
    refine ⟨⟨Laurent.monomial sa.lam _, sa.monomial_mem_algebra hc⟩,
      Laurent.monomial_isHomogeneousOfDegree _ _, fun hmem => hyQ ?_⟩
    have heq : D.includeBase ⟨Laurent.monomial sa.lam _, sa.monomial_mem_algebra hc⟩ = y := by
      apply Subtype.ext
      show AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree
        (Laurent.monomial sa.lam _) = _
      conv_rhs => rw [eq_monomial_of_isHomogeneousOfDegree hy]
      simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
      rfl
    rw [Ideal.mem_comap, heq] at hmem
    exact hmem

private def LinkCond {m : ℕ} (lam : Fin m → ℤ) (M j : ℕ) (N : Set (Fin (m + 1) → ℤ)) : Prop :=
  ((Fin.snoc ((M : ℤ) • lam) (-(j : ℤ)) : Fin (m + 1) → ℤ) ∈ N →
      ∀ δ : Fin (m + 1) → ℤ, ∃ c M' : ℕ, 1 ≤ c ∧
        (M' : ℤ) • (Fin.snoc ((M : ℤ) • lam) (-(j : ℤ)) : Fin (m + 1) → ℤ) + (c : ℤ) • δ ∈ N) ∧
    ((Fin.snoc ((M : ℤ) • lam) (-(j : ℤ)) : Fin (m + 1) → ℤ) ∉ N →
      ∃ φ : (Fin (m + 1) → ℤ) →+ ℤ, (∀ w ∈ N, 0 ≤ φ w) ∧
        φ (Fin.snoc ((M : ℤ) • lam) (-(j : ℤ))) < 0) ∧
    ((Fin.snoc ((M : ℤ) • lam) (-(j : ℤ)) : Fin (m + 1) → ℤ) ∈ N ↔
      (Fin.snoc lam 0 : Fin (m + 1) → ℤ) ∈ N ∧ ∃ w ∈ N, w (Fin.last m) < 0)

private theorem linkLocal_link_iff {R : Type*} [CommRing R] {m : ℕ} {sa : AffineStage R m}
    (D : sa.StageFiltration) {M j : ℕ} (hM : 1 ≤ M) :
    D.Link M j hM ↔ ∀ Q : Ideal D.plus, Q.IsPrime → LinkCond sa.lam M j (degreeSet Q) := by
  have hex : ∀ Q : Ideal D.plus, (∃ (y : D.plus) (v : Fin (m + 1) → ℤ),
      (y : Laurent R (m + 1)).IsHomogeneousOfDegree v ∧ v (Fin.last m) < 0 ∧ y ∉ Q) ↔
        ∃ w ∈ degreeSet Q, w (Fin.last m) < 0 := by
    intro Q
    constructor
    · rintro ⟨y, w, hy, hw, hyQ⟩
      exact ⟨w, ⟨y, hy, hyQ⟩, hw⟩
    · rintro ⟨w, ⟨y, hy, hyQ⟩, hw⟩
      exact ⟨y, w, hy, hw, hyQ⟩
  constructor
  · rintro ⟨hS2, hgood⟩ Q hQ
    refine ⟨(hS2 Q hQ).1, (hS2 Q hQ).2, ?_⟩
    rw [← linkLocal_good_comap_iff D Q, ← hex Q]
    exact hgood Q hQ
  · intro h
    refine ⟨fun Q hQ => ⟨(h Q hQ).1, (h Q hQ).2.1⟩, fun Q hQ => ?_⟩
    have h3 := (h Q hQ).2.2
    rw [← linkLocal_good_comap_iff D Q, ← hex Q] at h3
    exact h3

theorem link_of_cover (F : st.Filtration) {M j : ℕ} (hM : 1 ≤ M) {ι : Type*}
    (V : ι → X.affineOpens) (hV : ⨆ i, (V i : X.Opens) = ⊤)
    (h : ∀ i, (F.D (V i)).Link M j hM) (U : X.affineOpens) : (F.D U).Link M j hM := by
  classical
  rw [linkLocal_link_iff]
  intro Q hQ
  have := hQ
  let P : PrimeSpectrum Γ(X, U) :=
    ⟨Q.comap (algebraMap Γ(X, U) (F.D U).plus), Ideal.comap_isPrime _ _⟩
  have hptU : U.2.fromSpec P ∈ (U : X.Opens) := by
    have : U.2.fromSpec P ∈ Set.range U.2.fromSpec := ⟨P, rfl⟩
    rwa [U.2.range_fromSpec] at this
  obtain ⟨i, hi⟩ : ∃ i, U.2.fromSpec P ∈ (V i : X.Opens) := by
    have : U.2.fromSpec P ∈ (⨆ i, (V i : X.Opens)) := by
      rw [hV]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this
  obtain ⟨f, g, hfg, hpt⟩ := exists_basicOpen_le_affine_inter U.2 (V i).2 _ ⟨hptU, hi⟩
  have hf : algebraMap Γ(X, U) (F.D U).plus f ∉ Q := by
    have h1 : P ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen f := hpt
    rw [U.2.fromSpec_preimage_basicOpen] at h1
    exact (PrimeSpectrum.mem_basicOpen f P).1 h1
  let instf : Algebra Γ(X, U) Γ(X, X.basicOpen f) := inferInstance
  have ef : ∀ v, ((F.D U).plusIdeal v).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) =
      (F.D (X.affineBasicOpen f)).plusIdeal v := F.map_plusIdeal U f
  have hlf : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  obtain ⟨Q₁, hQ₁, hN₁⟩ := @linkLocal_up _ _ _ _ instf _ _ _ (F.D U)
    (F.D (X.affineBasicOpen f)) ef f hlf Q hQ hf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  obtain ⟨Q₂, hQ₂, hN₂⟩ : ∃ Q₂ : Ideal (F.D (X.affineBasicOpen g)).plus, Q₂.IsPrime ∧
      degreeSet Q₂ = degreeSet Q₁ := by
    revert Q₁
    rw [← hW]
    intro Q₁ hQ₁ _
    exact ⟨Q₁, hQ₁, rfl⟩
  let instg : Algebra Γ(X, V i) Γ(X, X.basicOpen g) := inferInstance
  have eg : ∀ v, ((F.D (V i)).plusIdeal v).map (algebraMap Γ(X, V i) Γ(X, X.basicOpen g)) =
      (F.D (X.affineBasicOpen g)).plusIdeal v := F.map_plusIdeal (V i) g
  have hlg : IsLocalization.Away g Γ(X, X.basicOpen g) := (V i).2.isLocalization_basicOpen g
  obtain ⟨Q₃, hQ₃, hN₃⟩ := @linkLocal_down _ _ _ _ instg _ _ _
    (F.D (V i)) (F.D (X.affineBasicOpen g)) eg g hlg Q₂ hQ₂
  have hc := (linkLocal_link_iff (F.D (V i)) hM).1 (h i) Q₃ hQ₃
  have hN : degreeSet Q₃ = degreeSet Q := hN₃.trans (hN₂.trans hN₁)
  rw [hN] at hc
  exact hc

theorem exists_link (F : st.Filtration) [CompactSpace X]
    (h : ∀ U : X.affineOpens, (st.affine U).S1 ∧ (st.affine U).S2) :
    ∃ (M j : ℕ) (hM : 1 ≤ M), 1 ≤ j ∧ ∀ U : X.affineOpens, (F.D U).Link M j hM := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => U.1.isOpen) (by
      intro x _
      have : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top X]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1 this
      exact Set.mem_iUnion.2 ⟨U, hU⟩)
  choose j₀ hj₀1 hj₀ using fun U : X.affineOpens => (F.D U).exists_lambdaChoice (h U).1 (h U).2
  have hJpos : 0 < ∏ U ∈ t, j₀ U := Finset.prod_pos fun U _ => hj₀1 U
  have hdiv : ∀ U ∈ t, j₀ U ∣ ∏ U ∈ t, j₀ U := fun U hU => Finset.dvd_prod_of_mem _ hU
  have hex : ∀ U ∈ t, ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → (F.D U).LambdaChoice M (∏ U ∈ t, j₀ U) := by
    intro U hU
    have hmul := Nat.div_mul_cancel (hdiv U hU)
    have hc : 1 ≤ (∏ U ∈ t, j₀ U) / j₀ U := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, zero_mul] at hmul
      omega
    obtain ⟨M₀, hM₀⟩ := hj₀ U _ hc
    refine ⟨M₀, fun M hM => ?_⟩
    have := hM₀ M hM
    rwa [hmul] at this
  choose! M₀ hM₀ using hex
  refine ⟨t.sup M₀ + 1, ∏ U ∈ t, j₀ U, by omega, hJpos, fun U => ?_⟩
  refine link_of_cover (F := F) (by omega) (fun U : t => (U : X.affineOpens)) ?_ (fun U => ?_) U
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  · have hle : M₀ U.1 ≤ t.sup M₀ + 1 := (Finset.le_sup (f := M₀) U.2).trans (Nat.le_succ _)
    exact (F.D U.1).link_of_lambdaChoice (h U.1).2 _ (hM₀ U.1 U.2 _ hle)

end Stage

end LargeCharacteristic

end
