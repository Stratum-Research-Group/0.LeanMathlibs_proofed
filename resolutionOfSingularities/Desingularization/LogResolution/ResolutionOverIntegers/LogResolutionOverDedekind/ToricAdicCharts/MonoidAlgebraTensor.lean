import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.CompletedBaseChange
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (monoidAlgebraLift monoidAlgebraLift_single)

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (tt : Fin l → K'ˣ)

noncomputable def chartMonomialHom : Multiplicative Q →* A where
  toFun q := ⟨unitMonomial e ((Multiplicative.toAdd q : Q) : Fin r → ℤ), T.emem _ (Multiplicative.toAdd q).2⟩
  map_one' := Subtype.ext (unitMonomial_zero e)
  map_mul' a b := Subtype.ext (by
    show unitMonomial e (((Multiplicative.toAdd a : Q) : Fin r → ℤ) + ((Multiplicative.toAdd b : Q) : Fin r → ℤ)) = _
    rw [unitMonomial_add]; rfl)

noncomputable def extendedMonomialHom (tt : Fin l → K'ˣ) : Multiplicative Q' →* K' :=
  (laurentMonomialHom (appendUnits e tt)).comp (AddMonoidHom.toMultiplicative Q'.subtype)

theorem extendedMonomialHom_apply (q : Q') : extendedMonomialHom (e := e) (Q' := Q') tt (Multiplicative.ofAdd q) = unitMonomial (appendUnits e tt) (q : Fin (r + l) → ℤ) :=
  rfl

def MonoidAlgebraTensor : Type u :=
  @TensorProduct (AddMonoidAlgebra ULiftInt.{u} Q) _ (AddMonoidAlgebra ULiftInt.{u} Q') A _ _ (ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom (appendZeroSubmonoidHom hQ)).toModule
    (monoidAlgebraLift (chartMonomialHom T)).toAlgebra.toModule

noncomputable def tensorCommRing : CommRing (MonoidAlgebraTensor T hQ) :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  Algebra.TensorProduct.instCommRing

noncomputable instance instCommRingMonoidAlgebraTensor : CommRing (MonoidAlgebraTensor T hQ) := tensorCommRing T hQ

noncomputable def includeMonoidAlgebra : AddMonoidAlgebra ULiftInt.{u} Q' →+* MonoidAlgebraTensor T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

noncomputable def includeSubalgebra : A →+* MonoidAlgebraTensor T hQ :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra ULiftInt.{u} Q) (A := AddMonoidAlgebra ULiftInt.{u} Q')).toRingHom

theorem includeMonoidAlgebra_single_appendZero (q : Q) : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) = includeSubalgebra T hQ (chartMonomialHom T (Multiplicative.ofAdd q)) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  show AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1 ⊗ₜ (1 : A) = (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ chartMonomialHom T (Multiplicative.ofAdd q)
  rw [← ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (appendZeroSubmonoidHom hQ) q, ← monoidAlgebraLift_single (chartMonomialHom T) q, Algebra.algebraMap_eq_smul_one,
    ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (chartMonomialHom T)), Algebra.algebraMap_eq_smul_one (AddMonoidAlgebra.single q 1),
    ← TensorProduct.smul_tmul]

theorem monoidAlgebraTensor_induction {P : MonoidAlgebraTensor T hQ → Prop} (h0 : P 0) (hm : ∀ m a, P (includeMonoidAlgebra T hQ m * includeSubalgebra T hQ a))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : MonoidAlgebraTensor T hQ) : P x := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul m a =>
    have := hm m a
    have e : includeMonoidAlgebra T hQ m * includeSubalgebra T hQ a = m ⊗ₜ a := by
      have h2 := Algebra.TensorProduct.tmul_mul_tmul (R := AddMonoidAlgebra ULiftInt.{u} Q) m (1 : AddMonoidAlgebra ULiftInt.{u} Q')
        (1 : A) a
      rw [mul_one, one_mul] at h2
      exact h2
    rwa [e] at this
  | add x y hx hy => exact hadd x y hx hy

noncomputable def tensorLift {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y)
    (h : ∀ q : Q, f1 (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) = f2 (chartMonomialHom T (Multiplicative.ofAdd q))) : MonoidAlgebraTensor T hQ →+* Y :=
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (chartMonomialHom T))).toAlgebra
  have hc : f1.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q')) = f2.comp (monoidAlgebraLift (chartMonomialHom T)) := by
    apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
    intro q
    simp only [RingHom.comp_apply]
    rw [monoidAlgebraLift_single, ← h q]
    congr 1
    exact ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single (appendZeroSubmonoidHom hQ) q
  (Algebra.TensorProduct.lift
    ({ toRingHom := f1, commutes' := fun x => by
        show f1 (algebraMap _ _ x) = f2 (monoidAlgebraLift (chartMonomialHom T) x)
        rw [← RingHom.comp_apply f2, ← hc]; rfl } : AddMonoidAlgebra ULiftInt.{u} Q' →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    ({ toRingHom := f2, commutes' := fun x => rfl } : A →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorLift_includeMonoidAlgebra {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (m) :
    tensorLift T hQ f1 f2 h (includeMonoidAlgebra T hQ m) = f1 m := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (chartMonomialHom T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (m ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem tensorLift_includeSubalgebra {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y) (f2 : A →+* Y) (h) (a) :
    tensorLift T hQ f1 f2 h (includeSubalgebra T hQ a) = f2 a := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  letI := (f2.comp (monoidAlgebraLift (chartMonomialHom T))).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ a) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem includeMonoidAlgebra_algebraMap (x : AddMonoidAlgebra ULiftInt.{u} Q) :
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    includeMonoidAlgebra T hQ (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x) = includeSubalgebra T hQ (monoidAlgebraLift (chartMonomialHom T) x) := by
  letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ); letI := (monoidAlgebraLift (chartMonomialHom T)).toAlgebra
  show algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') x ⊗ₜ (1 : A) =
    (1 : AddMonoidAlgebra ULiftInt.{u} Q') ⊗ₜ monoidAlgebraLift (chartMonomialHom T) x
  rw [Algebra.algebraMap_eq_smul_one, ← RingHom.algebraMap_toAlgebra (monoidAlgebraLift (chartMonomialHom T)),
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

noncomputable def toExtensionField : MonoidAlgebraTensor T hQ →+* K' :=
  tensorLift T hQ (monoidAlgebraLift (extendedMonomialHom (e := e) (Q' := Q') tt)) ((algebraMap K K').comp A.val) (fun q => by
    rw [monoidAlgebraLift_single, extendedMonomialHom_apply, coe_appendZeroSubmonoidHom_apply, unitMonomial_appendUnits_append_zero]; rfl)

theorem toExtensionField_includeMonoidAlgebra (m : AddMonoidAlgebra ULiftInt.{u} Q') : toExtensionField T hQ tt (includeMonoidAlgebra T hQ m) = monoidAlgebraLift (extendedMonomialHom (e := e) (Q' := Q') tt) m :=
  tensorLift_includeMonoidAlgebra T hQ _ _ _ m

theorem toExtensionField_includeSubalgebra (a : A) : toExtensionField T hQ tt (includeSubalgebra T hQ a) = algebraMap K K' (a : K) := tensorLift_includeSubalgebra T hQ _ _ _ a

theorem range_toExtensionField : Set.range (toExtensionField T hQ tt) = (adjoinMonomials A Q' (appendUnits e tt) : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using monoidAlgebraTensor_induction T hQ with
    | h0 => simp
    | hadd x y hx hy => rw [map_add]; exact (adjoinMonomials A Q' (appendUnits e tt)).add_mem hx hy
    | hm m a =>
      rw [map_mul, toExtensionField_includeMonoidAlgebra, toExtensionField_includeSubalgebra]
      refine (adjoinMonomials A Q' (appendUnits e tt)).mul_mem ?_ (Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField a.2)))
      induction m using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact (adjoinMonomials A Q' (appendUnits e tt)).zero_mem
      | add f g hf hg => rw [map_add]; exact (adjoinMonomials A Q' (appendUnits e tt)).add_mem hf hg
      | single q b =>
        exact monoidAlgebraLift_single_mem _ _ q b (by rw [extendedMonomialHom_apply]; exact Algebra.subset_adjoin (Or.inr ⟨q, q.2, rfl⟩))
  · intro x hx
    change x ∈ adjoinMonomials A Q' (appendUnits e tt) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨includeSubalgebra T hQ ⟨a, ha⟩, toExtensionField_includeSubalgebra T hQ tt _⟩
      · exact ⟨includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨q, hq⟩ 1), by rw [toExtensionField_includeMonoidAlgebra, monoidAlgebraLift_single, extendedMonomialHom_apply]⟩
    | algebraMap a =>
      exact ⟨includeSubalgebra T hQ (algebraMap Λ A a), by rw [toExtensionField_includeSubalgebra]; simp [IsScalarTower.algebraMap_apply Λ K K']⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, ha, hb]⟩

noncomputable def toAdjoinMonomials : MonoidAlgebraTensor T hQ →+* adjoinMonomials A Q' (appendUnits e tt) :=
  (toExtensionField T hQ tt).codRestrict (adjoinMonomials A Q' (appendUnits e tt)) (fun x => by
    have : toExtensionField T hQ tt x ∈ Set.range (toExtensionField T hQ tt) := ⟨x, rfl⟩
    rw [range_toExtensionField] at this; exact this)

theorem toAdjoinMonomials_surjective : Function.Surjective (toAdjoinMonomials T hQ tt) := by
  rintro ⟨y, hy⟩
  have : y ∈ Set.range (toExtensionField T hQ tt) := by rw [range_toExtensionField]; exact hy
  obtain ⟨x, rfl⟩ := this
  exact ⟨x, rfl⟩

theorem coe_toAdjoinMonomials (x : MonoidAlgebraTensor T hQ) : ((toAdjoinMonomials T hQ tt x : adjoinMonomials A Q' (appendUnits e tt)) : K') = toExtensionField T hQ tt x := rfl

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ) {q₀ : Fin r → ℤ}

noncomputable def alphaMonomial : MonoidAlgebraTensor T hQ := includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨_, hα'⟩ 1)

theorem includeMonoidAlgebra_single_mul (a b : Q') : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single a 1) * includeMonoidAlgebra T hQ (AddMonoidAlgebra.single b 1) =
    includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (a + b) 1) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem includeMonoidAlgebra_single_pow (a : Q') (N : ℕ) : includeMonoidAlgebra T hQ (AddMonoidAlgebra.single a 1) ^ N =
    includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (N • a) 1) := by
  rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]

noncomputable def alphaShiftMonomial (hq₀ : q₀ ∈ Q) : A := chartMonomialHom T (Multiplicative.ofAdd ⟨α, T.αmem⟩) * chartMonomialHom T (Multiplicative.ofAdd ⟨q₀, hq₀⟩)

def HasMonomialDenominator (hq₀ : q₀ ∈ Q) (x : MonoidAlgebraTensor T hQ) : Prop := ∃ N : ℕ, ∃ a : A, includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ N * x = includeSubalgebra T hQ a

theorem hasMonomialDenominator_zero (hq₀ : q₀ ∈ Q) : HasMonomialDenominator T hQ hq₀ 0 := ⟨0, 0, by simp⟩

theorem hasMonomialDenominator_mul_includeSubalgebra (hq₀ : q₀ ∈ Q) {x : MonoidAlgebraTensor T hQ} (b : A) (hx : HasMonomialDenominator T hQ hq₀ x) : HasMonomialDenominator T hQ hq₀ (x * includeSubalgebra T hQ b) := by
  obtain ⟨N, a, h⟩ := hx
  exact ⟨N, a * b, by rw [← mul_assoc, h, map_mul]⟩

theorem hasMonomialDenominator_add (hq₀ : q₀ ∈ Q) {x y : MonoidAlgebraTensor T hQ} (hx : HasMonomialDenominator T hQ hq₀ x) (hy : HasMonomialDenominator T hQ hq₀ y) : HasMonomialDenominator T hQ hq₀ (x + y) := by
  obtain ⟨N, a, h1⟩ := hx
  obtain ⟨M, b, h2⟩ := hy
  refine ⟨N + M, alphaShiftMonomial T hq₀ ^ M * a + alphaShiftMonomial T hq₀ ^ N * b, ?_⟩
  have e1 : includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ (N + M) * (x + y) = includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ M * (includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ N * x) +
      includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ N * (includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ M * y) := by ring
  rw [e1, h1, h2, map_add, map_mul, map_mul, map_pow, map_pow]

theorem hasMonomialDenominator_single (hq₀ : q₀ ∈ Q) (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = Fin.append (b + s • α + t • q₀) 0)
    (q : Q') : HasMonomialDenominator T hQ hq₀ (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single q 1)) := by
  obtain ⟨b, hb, s, t, hq⟩ := hD1 q q.2
  set N : ℕ := (-s).toNat + (-t).toNat with hN
  have hk1 : (0 : ℤ) ≤ s + N := by rw [hN]; omega
  have hk2 : (0 : ℤ) ≤ t + N := by rw [hN]; omega
  set k1 := (s + N).toNat with hk1d
  set k2 := (t + N).toNat with hk2d
  have hw : b + k1 • α + k2 • q₀ ∈ Q := Q.add_mem (Q.add_mem hb (Q.nsmul_mem T.αmem k1)) (Q.nsmul_mem hq₀ k2)
  refine ⟨N, chartMonomialHom T (Multiplicative.ofAdd ⟨_, hw⟩), ?_⟩
  rw [alphaShiftMonomial, map_mul, ← includeMonoidAlgebra_single_appendZero, ← includeMonoidAlgebra_single_appendZero, ← includeMonoidAlgebra_single_appendZero, includeMonoidAlgebra_single_mul, includeMonoidAlgebra_single_pow, includeMonoidAlgebra_single_mul]
  congr 2
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, coe_appendZeroSubmonoidHom_apply]
  rw [hq]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.add_apply, Pi.smul_apply, Fin.append_left, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    have e1 : (k1 : ℤ) = s + N := Int.toNat_of_nonneg hk1
    have e2 : (k2 : ℤ) = t + N := Int.toNat_of_nonneg hk2
    push_cast
    rw [e1, e2]; ring
  · simp

theorem hasMonomialDenominator_includeMonoidAlgebra (hq₀ : q₀ ∈ Q) (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = Fin.append (b + s • α + t • q₀) 0)
    (m : AddMonoidAlgebra ULiftInt.{u} Q') : HasMonomialDenominator T hQ hq₀ (includeMonoidAlgebra T hQ m) := by
  induction m using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact hasMonomialDenominator_zero T hQ hq₀
  | add f g hf hg => rw [map_add]; exact hasMonomialDenominator_add T hQ hq₀ hf hg
  | single q b =>
    letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    have e1 : (AddMonoidAlgebra.single q b : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
        algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 b) := by
      show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (appendZeroSubmonoidHom hQ) (AddMonoidAlgebra.single 0 b)
      rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    rw [e1, map_mul, includeMonoidAlgebra_algebraMap]
    exact hasMonomialDenominator_mul_includeSubalgebra T hQ hq₀ _ (hasMonomialDenominator_single T hQ hq₀ hD1 q)

theorem hasMonomialDenominator (hq₀ : q₀ ∈ Q) (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = Fin.append (b + s • α + t • q₀) 0)
    (x : MonoidAlgebraTensor T hQ) : HasMonomialDenominator T hQ hq₀ x := by
  induction x using monoidAlgebraTensor_induction T hQ with
  | h0 => exact hasMonomialDenominator_zero T hQ hq₀
  | hm m a => exact hasMonomialDenominator_mul_includeSubalgebra T hQ hq₀ a (hasMonomialDenominator_includeMonoidAlgebra T hQ hq₀ hD1 m)
  | hadd x y hx hy => exact hasMonomialDenominator_add T hQ hq₀ hx hy

theorem exists_alphaMonomial_pow_mul_eq_zero_of_toExtensionField (hq₀ : q₀ ∈ Q) (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = Fin.append (b + s • α + t • q₀) 0)
    (hD2 : ∃ a ∈ Q', ∃ s : ℤ, Fin.append (-q₀) (0 : Fin l → ℤ) = a + s • Fin.append α 0)
    (x : MonoidAlgebraTensor T hQ) (hx : toExtensionField T hQ tt x = 0) : ∃ N : ℕ, alphaMonomial T hQ hα' ^ N * x = 0 := by
  obtain ⟨N, a, h⟩ := hasMonomialDenominator T hQ hq₀ hD1 x
  have ha : a = 0 := by
    have h2 := congrArg (toExtensionField T hQ tt) h
    rw [map_mul, hx, mul_zero, toExtensionField_includeSubalgebra] at h2
    exact Subtype.ext ((map_eq_zero_iff _ (algebraMap K K').injective).mp h2.symm)
  rw [ha, map_zero] at h
  obtain ⟨a₁, ha₁, s₁, hs₁⟩ := hD2
  set j := (s₁ - 1).toNat with hj
  set k := (1 - s₁).toNat with hk
  have hvec : a₁ + Fin.append α 0 + Fin.append q₀ 0 + j • Fin.append α 0 = k • (Fin.append α (0 : Fin l → ℤ)) := by
    have ej : (j : ℤ) - k = s₁ - 1 := by rw [hj, hk]; omega
    have hneg : Fin.append (-q₀) (0 : Fin l → ℤ) = -Fin.append q₀ 0 := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have ha1 : a₁ = -Fin.append q₀ 0 - s₁ • Fin.append α (0 : Fin l → ℤ) := by rw [← hneg, hs₁]; abel
    rw [ha1]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply]
    have : (k : ℤ) = 1 - s₁ + j := by omega
    rw [this]; ring
  set c1 := includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (⟨a₁, ha₁⟩ : Q') 1) with hc1
  have hprod : c1 * includeSubalgebra T hQ (alphaShiftMonomial T hq₀) * alphaMonomial T hQ hα' ^ j = alphaMonomial T hQ hα' ^ k := by
    rw [alphaShiftMonomial, map_mul, ← includeMonoidAlgebra_single_appendZero, ← includeMonoidAlgebra_single_appendZero, hc1, alphaMonomial, includeMonoidAlgebra_single_pow, includeMonoidAlgebra_single_pow, includeMonoidAlgebra_single_mul,
      includeMonoidAlgebra_single_mul, includeMonoidAlgebra_single_mul]
    congr 2
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, coe_appendZeroSubmonoidHom_apply]
    rw [← add_assoc]; exact hvec
  refine ⟨k * N, ?_⟩
  calc alphaMonomial T hQ hα' ^ (k * N) * x = (c1 ^ N * alphaMonomial T hQ hα' ^ (j * N)) * (includeSubalgebra T hQ (alphaShiftMonomial T hq₀) ^ N * x) := by
        rw [pow_mul, ← hprod]; ring
    _ = 0 := by rw [h, mul_zero]

end

end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
