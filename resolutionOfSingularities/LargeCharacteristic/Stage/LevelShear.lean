import LargeCharacteristic.Stage.PhaseOneDefs
import LargeCharacteristic.Stage.LaurentShear
import LargeCharacteristic.Stage.GradedSubalgebraIdeals

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r) (FF : ℤ → Ideal st.algebra)
  (e : Fin r → ℕ) (st' : AffineStage R (r + 1))

theorem levelShearMap_coeff_mem (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra)
    (k : Fin 1 → ℤ) : (laurentShear e (x : Laurent R (r + 1))).coeff k ∈ st.algebra := by
  intro l
  rw [laurentShear_coeff_coeff]
  obtain ⟨h, -⟩ := (hst' l (k 0 + ∑ j, (e j : ℤ) * l j) _).1 (x.2 _)
  have := h l
  simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using this

theorem levelShearMap_coeff_mem_FF (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra)
    (k : Fin 1 → ℤ) :
    (⟨_, levelShearMap_coeff_mem st FF e st' hst' x k⟩ : st.algebra) ∈ FF (-(k 0)) := by
  set y : st.algebra := ⟨_, levelShearMap_coeff_mem st FF e st' hst' x k⟩ with hy
  rw [gradedSub_eq_sum_component st.algebra_isGraded y]
  refine Ideal.sum_mem _ fun l _ => ?_
  have hc : (y : Laurent R r).coeff l = (x : Laurent R (r + 1)).coeff
      (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j)) := laurentShear_coeff_coeff e _ k l
  obtain ⟨h, hFF⟩ := (hst' l (k 0 + ∑ j, (e j : ℤ) * l j) ((y : Laurent R r).coeff l)).1
    (by rw [hc]; exact x.2 _)
  have hidx : (∑ j, (e j : ℤ) * l j - (k 0 + ∑ j, (e j : ℤ) * l j)) = -(k 0) := by ring
  rw [hidx] at hFF
  exact hFF

def levelShearIncl : Laurent st.algebra 1 →+* Laurent (Laurent R r) 1 :=
  AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (st.algebra.val : st.algebra →+* Laurent R r)

theorem levelShearIncl_injective : Function.Injective (levelShearIncl st) := by
  intro y y' h
  rw [← AddMonoidAlgebra.coeff_inj]
  refine Finsupp.ext fun k => ?_
  have := congrArg (fun z : Laurent (Laurent R r) 1 => z.coeff k) h
  simp only [levelShearIncl, AddMonoidAlgebra.coeff_mapRingHom] at this
  exact Subtype.ext this

def levelShearMapFun (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra) : Laurent st.algebra 1 :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
    (fun k => (⟨_, levelShearMap_coeff_mem st FF e st' hst' x k⟩ : st.algebra))
    ((laurentShear e (x : Laurent R (r + 1))).coeff.hasFiniteSupport.subset fun k hk => by
      simp only [Function.mem_support, ne_eq] at hk ⊢
      intro h0
      exact hk (Subtype.ext h0)))

theorem levelShearIncl_levelShearMapFun (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra) :
    levelShearIncl st (levelShearMapFun st FF e st' hst' x) = laurentShear e (x : Laurent R (r + 1)) := by
  rw [← AddMonoidAlgebra.coeff_inj]
  ext k
  simp only [levelShearIncl, AddMonoidAlgebra.coeff_mapRingHom, levelShearMapFun,
    AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
  rfl

def levelShearMap (hst' : IsLevelSuccessor st FF e st') : st'.algebra →+* Laurent st.algebra 1 where
  toFun := levelShearMapFun st FF e st' hst'
  map_one' := levelShearIncl_injective st (by
    rw [levelShearIncl_levelShearMapFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' x y := levelShearIncl_injective st (by
    rw [levelShearIncl_levelShearMapFun, map_mul, levelShearIncl_levelShearMapFun, levelShearIncl_levelShearMapFun,
      MulMemClass.coe_mul, map_mul])
  map_zero' := levelShearIncl_injective st (by
    rw [levelShearIncl_levelShearMapFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' x y := levelShearIncl_injective st (by
    rw [levelShearIncl_levelShearMapFun, map_add, levelShearIncl_levelShearMapFun, levelShearIncl_levelShearMapFun,
      AddMemClass.coe_add, map_add])

theorem levelShearIncl_levelShearMap (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra) :
    levelShearIncl st (levelShearMap st FF e st' hst' x) = laurentShear e (x : Laurent R (r + 1)) :=
  levelShearIncl_levelShearMapFun st FF e st' hst' x

theorem levelShearMap_injective (hst' : IsLevelSuccessor st FF e st') :
    Function.Injective (levelShearMap st FF e st' hst') := fun x y h => by
  have := congrArg (levelShearIncl st) h
  rw [levelShearIncl_levelShearMap, levelShearIncl_levelShearMap] at this
  exact Subtype.ext (laurentShear_injective e this)

theorem levelShearMap_coeff (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra) (k : Fin 1 → ℤ) :
    ((levelShearMap st FF e st' hst' x).coeff k : Laurent R r) = (laurentShear e (x : Laurent R (r + 1))).coeff k := by
  have := congrArg (fun z : Laurent (Laurent R r) 1 => z.coeff k) (levelShearIncl_levelShearMap st FF e st' hst' x)
  simpa [levelShearIncl, AddMonoidAlgebra.coeff_mapRingHom] using this

theorem levelShearMap_coeff_mem_FF' (hst' : IsLevelSuccessor st FF e st') (x : st'.algebra)
    (k : Fin 1 → ℤ) : (levelShearMap st FF e st' hst' x).coeff k ∈ FF (-(k 0)) := by
  have h := levelShearMap_coeff_mem_FF st FF e st' hst' x k
  convert h using 1
  exact Subtype.ext (levelShearMap_coeff st FF e st' hst' x k)

theorem levelShear_single_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι) (k : Fin 1 → ℤ)
    (g : ι → A) : ∑ i ∈ s, (AddMonoidAlgebra.single k (g i) : Laurent A 1) =
      AddMonoidAlgebra.single k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]

section Elements

variable (hst' : IsLevelSuccessor st FF e st')

include hst' in

theorem levelShearMap_monomial_mem {l : Fin r → ℤ} {c : ℤ} {a : R}
    (h : Laurent.monomial l a ∈ st.algebra)
    (hF : (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - c)) :
    Laurent.monomial (Fin.snoc l c) a ∈ st'.algebra := by
  classical
  intro v
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hv
  · subst hv
    exact (hst' l c a).2 ⟨h, hF⟩
  · exact Ideal.zero_mem _

theorem levelShearMap_monomial {l : Fin r → ℤ} {c : ℤ} {a : R}
    (h : Laurent.monomial l a ∈ st.algebra)
    (hF : (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - c)) :
    levelShearMap st FF e st' hst' ⟨_, levelShearMap_monomial_mem st FF e st' hst' h hF⟩ =
      AddMonoidAlgebra.single (fun _ => c - ∑ j, (e j : ℤ) * l j) ⟨_, h⟩ := by
  apply levelShearIncl_injective st
  rw [levelShearIncl_levelShearMap]
  simp only [levelShearIncl, AddMonoidAlgebra.mapRingHom_single]
  change laurentShear e (AddMonoidAlgebra.single (Fin.snoc l c) a) = _
  rw [laurentShear_single]
  congr 1
  · funext _
    simp [laurentShear_degree]
  · change _ = Laurent.monomial l a
    congr 1
    funext j
    simp

theorem levelShearMap_exists_single (hFF : ∀ i, IsHomogeneousIdealOf (FF i)) (i : ℤ) (f : st.algebra)
    (hf : f ∈ FF i) : ∃ y : st'.algebra,
      levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single (fun _ => -i) f := by
  classical
  have hcomp : ∀ l, ∃ y : st'.algebra, levelShearMap st FF e st' hst' y =
      AddMonoidAlgebra.single (fun _ => -i)
        (⟨Laurent.component (f : Laurent R r) l, st.algebra_isGraded f f.2 l⟩ : st.algebra) := by
    intro l
    have h : Laurent.monomial l ((f : Laurent R r).coeff l) ∈ st.algebra := st.algebra_isGraded f f.2 l
    have hF : (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - (∑ j, (e j : ℤ) * l j - i)) := by
      rw [show (∑ j, (e j : ℤ) * l j - (∑ j, (e j : ℤ) * l j - i)) = i by ring]
      exact hFF i f hf l h
    refine ⟨⟨_, levelShearMap_monomial_mem st FF e st' hst' h hF⟩, ?_⟩
    rw [levelShearMap_monomial st FF e st' hst' h hF]
    congr 1
    funext _
    ring
  choose y hy using hcomp
  refine ⟨∑ l ∈ (f : Laurent R r).coeff.support, y l, ?_⟩
  rw [map_sum]
  simp only [hy]
  rw [levelShear_single_sum, ← gradedSub_eq_sum_component st.algebra_isGraded f]

end Elements

section Base

variable (hst' : IsLevelSuccessor st FF e st')

theorem levelShearMap_exists_base (hFFtop : ∀ i : ℤ, i ≤ 0 → FF i = ⊤)
    (hFF : ∀ i, IsHomogeneousIdealOf (FF i)) (b : st.algebra) :
    ∃ y : st'.algebra, levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single 0 b := by
  obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF 0 b (by rw [hFFtop 0 le_rfl]; trivial)
  refine ⟨y, ?_⟩
  rw [hy]
  exact congrArg (fun k => AddMonoidAlgebra.single k b) (by funext _; simp)

def levelShearBase (hFFtop : ∀ i : ℤ, i ≤ 0 → FF i = ⊤) (hFF : ∀ i, IsHomogeneousIdealOf (FF i)) :
    st.algebra →+* st'.algebra where
  toFun b := Classical.choose (levelShearMap_exists_base st FF e st' hst' hFFtop hFF b)
  map_one' := levelShearMap_injective st FF e st' hst' (by
    rw [Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF 1), map_one]; rfl)
  map_mul' a b := levelShearMap_injective st FF e st' hst' (by
    rw [Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF _), map_mul,
      Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF a),
      Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF b),
      AddMonoidAlgebra.single_mul_single, add_zero])
  map_zero' := levelShearMap_injective st FF e st' hst' (by
    rw [Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF 0), map_zero,
      AddMonoidAlgebra.single_zero])
  map_add' a b := levelShearMap_injective st FF e st' hst' (by
    rw [Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF _), map_add,
      Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF a),
      Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF b),
      AddMonoidAlgebra.single_add])

theorem levelShearMap_levelShearBase (hFFtop : ∀ i : ℤ, i ≤ 0 → FF i = ⊤)
    (hFF : ∀ i, IsHomogeneousIdealOf (FF i)) (b : st.algebra) :
    levelShearMap st FF e st' hst' (levelShearBase st FF e st' hst' hFFtop hFF b) =
      AddMonoidAlgebra.single 0 b :=
  Classical.choose_spec (levelShearMap_exists_base st FF e st' hst' hFFtop hFF b)

theorem levelShearMap_tau_last (hFFtop : ∀ i : ℤ, i ≤ 0 → FF i = ⊤) :
    levelShearMap st FF e st' hst' (st'.tauElem (Fin.last r)) =
      AddMonoidAlgebra.single (fun _ => 1) 1 := by
  have h0 : Laurent.monomial (0 : Fin r → ℤ) (1 : R) ∈ st.algebra := by
    have := (st.algebra).one_mem
    simpa [Laurent.monomial, AddMonoidAlgebra.one_def] using this
  have hF : (⟨_, h0⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * (0 : Fin r → ℤ) j - 1) := by
    rw [hFFtop _ (by simp)]; trivial
  have heq : st'.tauElem (Fin.last r) = ⟨_, levelShearMap_monomial_mem st FF e st' hst' h0 hF⟩ := by
    apply Subtype.ext
    change Laurent.monomial (Pi.single (Fin.last r) 1) 1 = Laurent.monomial (Fin.snoc 0 1) 1
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Pi.single_apply, Fin.castSucc_ne_last]
  rw [heq, levelShearMap_monomial st FF e st' hst' h0 hF]
  congr 1
  funext _; simp

theorem levelShearMap_exists_part (y : st'.algebra) (k : Fin 1 → ℤ) :
    ∃ yk : st'.algebra, levelShearMap st FF e st' hst' yk =
        AddMonoidAlgebra.single k ((levelShearMap st FF e st' hst' y).coeff k) ∧
      ∀ Q : Ideal st'.algebra, IsHomogeneousIdealOf Q → y ∈ Q → yk ∈ Q := by
  classical
  set c := (levelShearMap st FF e st' hst' y).coeff k with hc
  have hterm : ∀ l, ∃ z : st'.algebra, levelShearMap st FF e st' hst' z =
        AddMonoidAlgebra.single k (⟨Laurent.component (c : Laurent R r) l, st.algebra_isGraded c c.2 l⟩ : st.algebra) ∧
      ∀ Q : Ideal st'.algebra, IsHomogeneousIdealOf Q → y ∈ Q → z ∈ Q := by
    intro l
    have hcoef : (c : Laurent R r).coeff l =
        (y : Laurent R (r + 1)).coeff (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j)) := by
      rw [hc, levelShearMap_coeff]; exact laurentShear_coeff_coeff e _ k l
    obtain ⟨h, hF⟩ := (hst' l (k 0 + ∑ j, (e j : ℤ) * l j) ((c : Laurent R r).coeff l)).1
      (by rw [hcoef]; exact y.2 _)
    refine ⟨⟨_, levelShearMap_monomial_mem st FF e st' hst' h hF⟩, ?_, ?_⟩
    · rw [levelShearMap_monomial st FF e st' hst' h hF]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      ring
    · intro Q hQ hy
      have := hQ y hy (Fin.snoc l (k 0 + ∑ j, (e j : ℤ) * l j))
        (st'.algebra_isGraded y y.2 _)
      convert this using 2
      change Laurent.monomial _ _ = Laurent.monomial _ _
      rw [hcoef]
  choose z hz1 hz2 using hterm
  refine ⟨∑ l ∈ (c : Laurent R r).coeff.support, z l, ?_, fun Q hQ hy => Ideal.sum_mem _ fun l _ => hz2 l Q hQ hy⟩
  rw [map_sum]
  simp only [hz1]
  rw [levelShear_single_sum, ← gradedSub_eq_sum_component st.algebra_isGraded c]

end Base

section Point

variable (hst' : IsLevelSuccessor st FF e st') (hFFtop : ∀ i : ℤ, i ≤ 0 → FF i = ⊤)
  (hFF : ∀ i, IsHomogeneousIdealOf (FF i))

include hFFtop in
theorem levelShearBase_monomial {l : Fin r → ℤ} {a : R} (h : Laurent.monomial l a ∈ st.algebra) :
    ((levelShearBase st FF e st' hst' hFFtop hFF ⟨_, h⟩ : st'.algebra) : Laurent R (r + 1)) =
      Laurent.monomial (Fin.snoc l (∑ j, (e j : ℤ) * l j)) a := by
  have hF : (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - ∑ j, (e j : ℤ) * l j) := by
    rw [sub_self, hFFtop 0 le_rfl]; trivial
  have := levelShearMap_injective st FF e st' hst' (a₁ := levelShearBase st FF e st' hst' hFFtop hFF ⟨_, h⟩)
    (a₂ := ⟨_, levelShearMap_monomial_mem st FF e st' hst' h hF⟩) (by
      rw [levelShearMap_levelShearBase, levelShearMap_monomial st FF e st' hst' h hF, sub_self]
      rfl)
  rw [this]

theorem levelShearBase_component (b : st.algebra) (l : Fin r → ℤ) :
    ((levelShearBase st FF e st' hst' hFFtop hFF ⟨_, st.algebra_isGraded b b.2 l⟩ : st'.algebra) :
        Laurent R (r + 1)) =
      Laurent.component ((levelShearBase st FF e st' hst' hFFtop hFF b : st'.algebra) : Laurent R (r + 1))
        (Fin.snoc l (∑ j, (e j : ℤ) * l j)) := by
  have h0 := levelShearBase_monomial st FF e st' hst' hFFtop hFF (l := l) (a := (b : Laurent R r).coeff l)
    (st.algebra_isGraded b b.2 l)
  refine h0.trans ?_
  unfold Laurent.component
  congr 1
  have h1 := levelShearMap_coeff st FF e st' hst' (levelShearBase st FF e st' hst' hFFtop hFF b) 0
  rw [levelShearMap_levelShearBase] at h1
  have h2 := congrArg (fun z : Laurent R r => z.coeff l) h1
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true] at h2
  rw [h2, laurentShear_coeff_coeff]
  simp

include hst' hFFtop in

theorem levelShearBase_comap_isPoint (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra)
    [q'.IsPrime] (hpt : st'.IsPoint q') :
    st.IsPoint (q'.comap (levelShearBase st FF e st' hst' hFFtop hFF)) := by
  refine ⟨Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro b hb l hl
    change levelShearBase st FF e st' hst' hFFtop hFF ⟨_, hl⟩ ∈ q'
    have := hpt.2.1 _ hb (Fin.snoc l (∑ j, (e j : ℤ) * l j))
      (st'.algebra_isGraded _ (levelShearBase st FF e st' hst' hFFtop hFF b).2 _)
    convert this using 1
    exact Subtype.ext (levelShearBase_component st FF e st' hst' hFFtop hFF b l)
  · obtain ⟨⟨a, hmem, hnot⟩, -⟩ := (hgood q' ‹_›).1 hpt.2.2
    have hcoef := hmem (Fin.snoc st.lam (∑ j, (e j : ℤ) * st.lam j))
    simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true] at hcoef
    obtain ⟨h, -⟩ := (hst' _ _ a).1 hcoef
    refine ⟨⟨_, h⟩, Laurent.monomial_isHomogeneousOfDegree _ _, fun hq => hnot ?_⟩
    have := hq
    change levelShearBase st FF e st' hst' hFFtop hFF ⟨_, h⟩ ∈ q' at this
    convert this using 1
    exact Subtype.ext (levelShearBase_monomial st FF e st' hst' hFFtop hFF h).symm

end Point

end LargeCharacteristic

end
