import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeToCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {G : Type*} [AddCommMonoid G] {X : Type u} [CommRing X]

noncomputable def monoidAlgebraLift (χ : Multiplicative G →* X) : AddMonoidAlgebra ULiftInt.{u} G →+* X :=
  letI : Algebra ULiftInt.{u} X := ((Int.castRingHom X).comp (ULift.ringEquiv.{0, u}).toRingHom).toAlgebra
  (AddMonoidAlgebra.lift ULiftInt.{u} X G χ).toRingHom

theorem monoidAlgebraLift_single (χ : Multiplicative G →* X) (g : G) :
    monoidAlgebraLift χ (AddMonoidAlgebra.single g 1) = χ (Multiplicative.ofAdd g) := by
  letI : Algebra ULiftInt.{u} X := ((Int.castRingHom X).comp (ULift.ringEquiv.{0, u}).toRingHom).toAlgebra
  show (AddMonoidAlgebra.lift ULiftInt.{u} X G χ) (AddMonoidAlgebra.single g 1) = _
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (tt : Fin l → K'ˣ)

noncomputable def subalgebraMonomial : Multiplicative Q →* A where
  toFun q := ⟨unitMonomial e ((Multiplicative.toAdd q : Q) : Fin r → ℤ), T.emem _ (Multiplicative.toAdd q).2⟩
  map_one' := Subtype.ext (unitMonomial_zero e)
  map_mul' a b := Subtype.ext (by
    show unitMonomial e (((Multiplicative.toAdd a : Q) : Fin r → ℤ) + ((Multiplicative.toAdd b : Q) : Fin r → ℤ)) = _
    rw [unitMonomial_add]; rfl)

noncomputable def extendedFieldMonomial (tt : Fin l → K'ˣ) : Multiplicative Q' →* K' :=
  (laurentMonomialHom (appendUnits e tt)).comp (AddMonoidHom.toMultiplicative Q'.subtype)

theorem extendedFieldMonomial_ofAdd (q : Q') : extendedFieldMonomial (e := e) (Q' := Q') tt (Multiplicative.ofAdd q) = unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ) :=
  rfl

def TensorSubalgebra : Type u :=
  @TensorProduct (AddMonoidAlgebra ULiftInt.{u} Q) _ (AddMonoidAlgebra ULiftInt.{u} Q') A _ _ (ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom (appendZeroSubmonoidHom hQ)).toModule
    (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra.toModule

noncomputable def commRingTensorSubalgebra : CommRing (TensorSubalgebra T hQ) :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  Algebra.TensorProduct.instCommRing

noncomputable instance instCommRingTensorSubalgebra : CommRing (TensorSubalgebra T hQ) := commRingTensorSubalgebra T hQ

noncomputable def tensorIncludeLeft : AddMonoidAlgebra ULiftInt.{u} Q' →+* TensorSubalgebra T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

noncomputable def tensorIncludeRight : A →+* TensorSubalgebra T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ULiftInt.{u} Q) (A := AddMonoidAlgebra ULiftInt.{u} Q')).toRingHom

theorem tensorIncludeLeft_single_appendZeroSubmonoidHom (q : Q) : tensorIncludeLeft T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) = tensorIncludeRight T hQ (subalgebraMonomial T (Multiplicative.ofAdd q)) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  show AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1 ⊗ₜ (1 : A) = (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ subalgebraMonomial T (Multiplicative.ofAdd q)
  rw [← ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (appendZeroSubmonoidHom hQ) q, ← monoidAlgebraLift_single (subalgebraMonomial T) q, Algebra.algebraMap_eq_smul_one,
    ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (subalgebraMonomial T)), Algebra.algebraMap_eq_smul_one (AddMonoidAlgebra.single q 1),
    ← TensorProduct.smul_tmul]

theorem tensorSubalgebra_induction {P : TensorSubalgebra T hQ → Prop} (h0 : P 0) (hm : ∀ m a, P (tensorIncludeLeft T hQ m * tensorIncludeRight T hQ a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : TensorSubalgebra T hQ) : P x := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul m a =>
    have := hm m a
    have e : tensorIncludeLeft T hQ m * tensorIncludeRight T hQ a = m ⊗ₜ a := by
      have h2 := Algebra.TensorProduct.tmul_mul_tmul (R := AddMonoidAlgebra ULiftInt.{u} Q) m (1 : AddMonoidAlgebra ULiftInt.{u} Q')
        (1 : A) a
      rw [mul_one, one_mul] at h2
      exact h2
    rwa [e] at this
  | add x y hx hy => exact hadd x y hx hy

noncomputable def tensorLift {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y)
    (h : ∀ q : Q, f1 (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) = f2 (subalgebraMonomial T (Multiplicative.ofAdd q))) : TensorSubalgebra T hQ →+* Y :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (subalgebraMonomial T))).toAlgebra
  have hc : f1.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q')) = f2.comp (monoidAlgebraLift (subalgebraMonomial T)) := by
    apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
    intro q
    simp only [RingHom.comp_apply]
    rw [monoidAlgebraLift_single, ← h q]
    congr 1
    exact ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (appendZeroSubmonoidHom hQ) q
  (Algebra.TensorProduct.lift
    ({ toRingHom := f1, commutes' := fun x => by
        show f1 (algebraMap _ _ x) = f2 (monoidAlgebraLift (subalgebraMonomial T) x)
        rw [← RingHom.comp_apply f2, ← hc]; rfl } : AddMonoidAlgebra ULiftInt.{u} Q' →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    ({ toRingHom := f2, commutes' := fun x => rfl } : A →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorLift_tensorIncludeLeft {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (m) :
    tensorLift T hQ f1 f2 h (tensorIncludeLeft T hQ m) = f1 m := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (subalgebraMonomial T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (m ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem tensorLift_tensorIncludeRight {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (a) :
    tensorLift T hQ f1 f2 h (tensorIncludeRight T hQ a) = f2 a := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (subalgebraMonomial T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ a) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem tensorIncludeLeft_eq_algebraMap (x : AddMonoidAlgebra ULiftInt.{u} Q) :
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    tensorIncludeLeft T hQ (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x) = tensorIncludeRight T hQ (monoidAlgebraLift (subalgebraMonomial T) x) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (subalgebraMonomial T)).toAlgebra
  show algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x ⊗ₜ (1 : A) =
    (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ monoidAlgebraLift (subalgebraMonomial T) x
  rw [Algebra.algebraMap_eq_smul_one, ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (subalgebraMonomial T)),
    Algebra.algebraMap_eq_smul_one x, ← TensorProduct.smul_tmul]

theorem monoidAlgebraLift_single_mem {G : Type*} [AddCommMonoid G] (B : Subalgebra Λ K')
    (χ : Multiplicative G →* K') (g : G) (b : ULiftInt.{u}) (h : χ (Multiplicative.ofAdd g) ∈ B) :
    monoidAlgebraLift χ (AddMonoidAlgebra.single g b) ∈ B := by
  have e1 : monoidAlgebraLift χ (AddMonoidAlgebra.single g b) = ((b.down : ℤ) : K') * χ (Multiplicative.ofAdd g) := by
    letI : Algebra ULiftInt.{u} K' := ((Int.castRingHom K').comp (ULift.ringEquiv.{0, u}).toRingHom).toAlgebra
    show (AddMonoidAlgebra.lift ULiftInt.{u} K' G χ) (AddMonoidAlgebra.single g b) = _
    rw [AddMonoidAlgebra.lift_single, Algebra.smul_def]; rfl
  rw [e1]
  exact B.mul_mem (intCast_mem B _) h

noncomputable def tensorToField : TensorSubalgebra T hQ →+* K' :=
  tensorLift T hQ (monoidAlgebraLift (extendedFieldMonomial (e := e) (Q' := Q') tt)) ((algebraMap K K').comp A.val) (fun q => by
    rw [monoidAlgebraLift_single, extendedFieldMonomial_ofAdd, coe_appendZeroSubmonoidHom_apply, unitMonomial_appendUnits_append_zero]; rfl)

theorem tensorToField_tensorIncludeLeft (m : AddMonoidAlgebra ULiftInt.{u} Q') : tensorToField T hQ tt (tensorIncludeLeft T hQ m) = monoidAlgebraLift (extendedFieldMonomial (e := e) (Q' := Q') tt) m :=
  tensorLift_tensorIncludeLeft T hQ _ _ _ m

theorem tensorToField_tensorIncludeRight (a : A) : tensorToField T hQ tt (tensorIncludeRight T hQ a) = algebraMap K K' (a : K) := tensorLift_tensorIncludeRight T hQ _ _ _ a

theorem range_tensorToField : Set.range (tensorToField T hQ tt) = (adjoinMonomials A Q' (appendUnits e tt) : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using tensorSubalgebra_induction T hQ with
    | h0 => simp
    | hadd x y hx hy => rw [map_add]; exact (adjoinMonomials A Q' (appendUnits e tt)).add_mem hx hy
    | hm m a =>
      rw [map_mul, tensorToField_tensorIncludeLeft, tensorToField_tensorIncludeRight]
      refine (adjoinMonomials A Q' (appendUnits e tt)).mul_mem ?_ (Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField a.2)))
      induction m using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact (adjoinMonomials A Q' (appendUnits e tt)).zero_mem
      | add f g hf hg => rw [map_add]; exact (adjoinMonomials A Q' (appendUnits e tt)).add_mem hf hg
      | single q b =>
        exact monoidAlgebraLift_single_mem _ _ q b (by rw [extendedFieldMonomial_ofAdd]; exact Algebra.subset_adjoin (Or.inr ⟨q, q.2, rfl⟩))
  · intro x hx
    change x ∈ adjoinMonomials A Q' (appendUnits e tt) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨tensorIncludeRight T hQ ⟨a, ha⟩, tensorToField_tensorIncludeRight T hQ tt _⟩
      · exact ⟨tensorIncludeLeft T hQ (AddMonoidAlgebra.single ⟨q, hq⟩ 1), by rw [tensorToField_tensorIncludeLeft, monoidAlgebraLift_single, extendedFieldMonomial_ofAdd]⟩
    | algebraMap a =>
      exact ⟨tensorIncludeRight T hQ (algebraMap Λ A a), by rw [tensorToField_tensorIncludeRight]; simp [IsScalarTower.algebraMap_apply Λ K K']⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb]⟩

noncomputable def tensorToAdjoin : TensorSubalgebra T hQ →+* adjoinMonomials A Q' (appendUnits e tt) :=
  (tensorToField T hQ tt).codRestrict (adjoinMonomials A Q' (appendUnits e tt)) (fun x => by
    have : tensorToField T hQ tt x ∈ Set.range (tensorToField T hQ tt) := ⟨x, rfl⟩
    rw [range_tensorToField] at this; exact this)

theorem tensorToAdjoin_surjective : Function.Surjective (tensorToAdjoin T hQ tt) := by
  rintro ⟨y, hy⟩
  have : y ∈ Set.range (tensorToField T hQ tt) := by rw [range_tensorToField]; exact hy
  obtain ⟨x, rfl⟩ := this
  exact ⟨x, rfl⟩

theorem coe_tensorToAdjoin (x : TensorSubalgebra T hQ) : ((tensorToAdjoin T hQ tt x : adjoinMonomials A Q' (appendUnits e tt)) : K') = tensorToField T hQ tt x := rfl

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0))

noncomputable def tensorInteriorMonomial : TensorSubalgebra T hQ := tensorIncludeLeft T hQ (AddMonoidAlgebra.single ⟨_, hα'.1⟩ 1)

theorem tensorInteriorMonomial_eq : tensorInteriorMonomial T hQ hα' = tensorIncludeRight T hQ (subalgebraMonomial T (Multiplicative.ofAdd ⟨α, T.αint.1⟩)) := by
  rw [tensorInteriorMonomial, ← tensorIncludeLeft_single_appendZeroSubmonoidHom]; rfl

theorem tensorIncludeLeft_single_mul (a b : Q') : tensorIncludeLeft T hQ (AddMonoidAlgebra.single a 1) * tensorIncludeLeft T hQ (AddMonoidAlgebra.single b 1) =
    tensorIncludeLeft T hQ (AddMonoidAlgebra.single (a + b) 1) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem tensorIncludeLeft_single_pow (a : Q') (N : ℕ) : tensorIncludeLeft T hQ (AddMonoidAlgebra.single a 1) ^ N =
    tensorIncludeLeft T hQ (AddMonoidAlgebra.single (N • a) 1) := by
  rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]

def HasMonomialNormalForm (x : TensorSubalgebra T hQ) : Prop := ∃ N : ℕ, ∃ D : Finset (Fin l → ℤ), ∃ s : (Fin l → ℤ) → A,
  tensorInteriorMonomial T hQ hα' ^ N * x = ∑ d ∈ D, tensorIncludeLeft T hQ (AddMonoidAlgebra.single (interiorShift hQ'T hα' d) 1) * tensorIncludeRight T hQ (s d)

theorem hasMonomialNormalForm_zero : HasMonomialNormalForm T hQ hQ'T hα' 0 := ⟨0, ∅, fun _ => 0, by simp⟩

theorem hasMonomialNormalForm_mul_tensorIncludeRight {x : TensorSubalgebra T hQ} (b : A) (hx : HasMonomialNormalForm T hQ hQ'T hα' x) : HasMonomialNormalForm T hQ hQ'T hα' (x * tensorIncludeRight T hQ b) := by
  obtain ⟨N, D, s, h⟩ := hx
  refine ⟨N, D, fun d => s d * b, ?_⟩
  rw [← mul_assoc, h, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_mul, mul_assoc]

theorem hasMonomialNormalForm_add {x y : TensorSubalgebra T hQ} (hx : HasMonomialNormalForm T hQ hQ'T hα' x) (hy : HasMonomialNormalForm T hQ hQ'T hα' y) :
    HasMonomialNormalForm T hQ hQ'T hα' (x + y) := by
  classical
  obtain ⟨N, D, s, h1⟩ := hx
  obtain ⟨M, E, s', h2⟩ := hy
  set a0 := subalgebraMonomial T (Multiplicative.ofAdd ⟨α, T.αint.1⟩) with ha0
  refine ⟨N + M, D ∪ E, fun d => (if d ∈ D then a0 ^ M * s d else 0) + (if d ∈ E then a0 ^ N * s' d else 0), ?_⟩
  set c := tensorInteriorMonomial T hQ hα' with hc
  have e1 : c ^ (N + M) * (x + y) = c ^ M * (c ^ N * x) + c ^ N * (c ^ M * y) := by ring
  rw [e1, h1, h2]
  simp only [Finset.mul_sum]
  rw [← sum_union_ite_mem_left D E, ← sum_union_ite_mem_right D E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_add, mul_add]
  congr 1
  · split_ifs
    · rw [map_mul, map_pow, ← tensorInteriorMonomial_eq T hQ hα', ← hc]; ring
    · simp
  · split_ifs
    · rw [map_mul, map_pow, ← tensorInteriorMonomial_eq T hQ hα', ← hc]; ring
    · simp

theorem hasMonomialNormalForm_single (q : Q') : HasMonomialNormalForm T hQ hQ'T hα' (tensorIncludeLeft T hQ (AddMonoidAlgebra.single q 1)) := by
  set a0 : Fin r → ℤ := fun i => (q : Fin (r + l) → ℤ) (Fin.castAdd l i) with ha0
  set d : Fin l → ℤ := fun j => (q : Fin (r + l) → ℤ) (Fin.natAdd r j) with hd
  obtain ⟨M, hM⟩ := exists_add_nsmul_mem_of_isInterior T.toric T.αint (a0 - interiorShiftMultiplicity hQ'T hα' d • α)
  refine ⟨M, {d}, fun _ => subalgebraMonomial T (Multiplicative.ofAdd ⟨_, hM⟩), ?_⟩
  rw [Finset.sum_singleton, ← tensorIncludeLeft_single_appendZeroSubmonoidHom, tensorIncludeLeft_single_mul, tensorInteriorMonomial, tensorIncludeLeft_single_pow, tensorIncludeLeft_single_mul]
  congr 2
  apply Subtype.ext
  have hq : (q : Fin (r + l) → ℤ) = Fin.append a0 d := (append_castAdd_natAdd _).symm
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, coe_appendZeroSubmonoidHom_apply, coe_interiorShift]
  rw [hq]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp; ring
  · simp

theorem hasMonomialNormalForm_tensorIncludeLeft (m : AddMonoidAlgebra ULiftInt.{u} Q') : HasMonomialNormalForm T hQ hQ'T hα' (tensorIncludeLeft T hQ m) := by
  induction m using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact hasMonomialNormalForm_zero T hQ hQ'T hα'
  | add f g hf hg => rw [map_add]; exact hasMonomialNormalForm_add T hQ hQ'T hα' hf hg
  | single q b =>
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    have e1 : (AddMonoidAlgebra.single q b : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
        algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 b) := by
      show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (appendZeroSubmonoidHom hQ) (AddMonoidAlgebra.single 0 b)
      rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [e1, map_mul, tensorIncludeLeft_eq_algebraMap]
    exact hasMonomialNormalForm_mul_tensorIncludeRight T hQ hQ'T hα' _ (hasMonomialNormalForm_single T hQ hQ'T hα' q)

theorem hasMonomialNormalForm (x : TensorSubalgebra T hQ) : HasMonomialNormalForm T hQ hQ'T hα' x := by
  induction x using tensorSubalgebra_induction T hQ with
  | h0 => exact hasMonomialNormalForm_zero T hQ hQ'T hα'
  | hm m a => exact hasMonomialNormalForm_mul_tensorIncludeRight T hQ hQ'T hα' a (hasMonomialNormalForm_tensorIncludeLeft T hQ hQ'T hα' m)
  | hadd x y hx hy => exact hasMonomialNormalForm_add T hQ hQ'T hα' hx hy

include hQ'T in
theorem exists_interiorMonomial_pow_mul_eq_zero_of_tensorToField (tt : Fin l → K'ˣ) (ht : AlgebraicIndependent K (fun i => (tt i : K'))) (x : TensorSubalgebra T hQ)
    (hx : tensorToField T hQ tt x = 0) : ∃ N : ℕ, tensorInteriorMonomial T hQ hα' ^ N * x = 0 := by
  obtain ⟨N, D, s, h⟩ := hasMonomialNormalForm T hQ hQ'T hα' x
  refine ⟨N, ?_⟩
  rw [h]
  have hsum : ∑ d ∈ D, algebraMap K K' (unitMonomial e (interiorShiftMultiplicity hQ'T hα' d • α) * (s d : K)) * unitMonomial tt d = 0 := by
    have h2 := congrArg (tensorToField T hQ tt) h
    rw [map_mul, hx, mul_zero, map_sum] at h2
    rw [h2]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [map_mul (tensorToField T hQ tt), tensorToField_tensorIncludeLeft, tensorToField_tensorIncludeRight, monoidAlgebraLift_single, extendedFieldMonomial_ofAdd, coe_interiorShift, appendUnits, unitMonomial_append, map_mul]
    ring
  have hz := laurentMonomialsLinearIndependent K K' tt ht D _ hsum
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have h3 : (s d : K) = 0 := by
    rcases mul_eq_zero.mp (hz d hd) with h4 | h4
    · exact absurd h4 (unitMonomial_ne_zero e _)
    · exact h4
  have h5 : s d = 0 := Subtype.ext h3
  rw [h5, map_zero, mul_zero]

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
