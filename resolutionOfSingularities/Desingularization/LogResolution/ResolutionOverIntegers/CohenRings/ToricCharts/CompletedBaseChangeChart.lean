import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.TensorSubalgebraMonomials
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {p r r' c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type u} [CommRing S]

noncomputable def baseChangeIncludeLeft (T : ToricFPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f; AddMonoidAlgebra ULiftInt.{u} Q' →+* ToricCompletedBaseChange.BaseChange Q Q' S :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  Algebra.TensorProduct.includeLeftRingHom

theorem baseChange_induction (T : ToricFPair p Q c S) (f : Q →+ Q') :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
    ∀ {P : ToricCompletedBaseChange.BaseChange Q Q' S → Prop}, P 0 → (∀ m s, P (baseChangeIncludeLeft T f m * baseChangeIncludeRight T f s)) → (∀ x y, P x → P y → P (x + y)) →
      ∀ x, P x := by
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  intro P h0 hm hadd x
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul m s =>
    have := hm m s
    have e : baseChangeIncludeLeft T f m * baseChangeIncludeRight T f s = m ⊗ₜ s := by
      have h2 := Algebra.TensorProduct.tmul_mul_tmul (R := AddMonoidAlgebra ULiftInt.{u} Q) m (1 : AddMonoidAlgebra ULiftInt.{u} Q')
        (1 : S) s
      rw [mul_one, one_mul] at h2
      exact h2
    rwa [e] at this
  | add x y hx hy => exact hadd x y hx hy

noncomputable def baseChangeLift (T : ToricFPair p Q c S) (f : Q →+ Q') {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y)
    (f2 : S →+* Y) (h : ∀ q : Q, f1 (AddMonoidAlgebra.single (f q) 1) = f2 (T.χ (Multiplicative.ofAdd q))) :
    letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f; ToricCompletedBaseChange.BaseChange Q Q' S →+* Y :=
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  letI := (f2.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) S)).toAlgebra
  have hc : f1.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q')) =
      f2.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) S) := by
    apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
    intro q
    simp only [RingHom.comp_apply]
    rw [ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom_algebraMap_single, FaceRetraction.algebraMonoidAlgebra_single T q, h q]
  (Algebra.TensorProduct.lift
    ({ toRingHom := f1, commutes' := fun x => by
        show f1 (algebraMap _ _ x) = f2 (algebraMap _ S x)
        rw [← RingHom.comp_apply f2, ← hc]; rfl } : AddMonoidAlgebra ULiftInt.{u} Q' →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    ({ toRingHom := f2, commutes' := fun x => rfl } : S →ₐ[AddMonoidAlgebra ULiftInt.{u} Q] Y)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem baseChangeLift_baseChangeIncludeLeft (T : ToricFPair p Q c S) (f : Q →+ Q') {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y)
    (f2 : S →+* Y) (h) (m : AddMonoidAlgebra ULiftInt.{u} Q') : baseChangeLift T f f1 f2 h (baseChangeIncludeLeft T f m) = f1 m := by
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  letI := (f2.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) S)).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (m ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

theorem baseChangeLift_baseChangeIncludeRight (T : ToricFPair p Q c S) (f : Q →+ Q') {Y : Type*} [CommRing Y] (f1 : AddMonoidAlgebra ULiftInt.{u} Q' →+* Y)
    (f2 : S →+* Y) (h) (s : S) : baseChangeLift T f f1 f2 h (baseChangeIncludeRight T f s) = f2 s := by
  letI := algebraMonoidAlgebra T; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  letI := (f2.comp (algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) S)).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ s) = _
  rw [Algebra.TensorProduct.lift_tmul]; simp

end

section
variable {p r r' c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin r' → ℤ)} {S : Type u}
  [CommRing S]

theorem monoidAlgebraLift_completedBaseChangeChart_character (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricChart p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (a : Q') (ha : IsInterior Q' (a : Fin r' → ℤ)) :
    monoidAlgebraLift (completedBaseChangeChart hp hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T hQ' f a ha).χ = (baseChangeToCompletion T.toToricFPair f a).comp (baseChangeIncludeLeft T.toToricFPair f) := by
  apply ToricCompletedBaseChange.addMonoidAlgebra_ringHom_ext
  intro q
  rw [monoidAlgebraLift_single]; rfl

theorem completedBaseChangeChart_interiorCharacter (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricChart p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (ha : IsInterior Q' ((f T.α : Q') : Fin r' → ℤ)) :
    (completedBaseChangeChart hp hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T hQ' f (f T.α) ha).interiorCharacter = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.interiorCharacter) := by
  letI := algebraMonoidAlgebra T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} f
  show baseChangeToCompletion T.toToricFPair f (f T.α)
    (AddMonoidAlgebra.single (f T.α) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : S)) = _
  rw [includeLeft_single_map_eq_includeRight_character]; rfl

theorem completedBaseChangeChart_definingElement (hp : p.Prime) (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u})
    (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p) (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})
    (T : ToricChart p Q c S) (hQ' : IsToric Q') (f : Q →+ Q') (ha : IsInterior Q' ((f T.α : Q') : Fin r' → ℤ)) :
    (completedBaseChangeChart hp hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T hQ' f (f T.α) ha).definingElement = baseChangeToCompletion T.toToricFPair f (f T.α) (baseChangeIncludeRight T.toToricFPair f T.definingElement) := by
  rw [ToricChart.definingElement, completedBaseChangeChart_interiorCharacter, ToricChart.definingElement, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast]; rfl

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ)
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

include hα' in
theorem isInterior_appendZeroSubmonoidHom_interiorPoint : IsInterior Q' ((appendZeroSubmonoidHom hQ T.T.α : Q') : Fin (r + l) → ℤ) := by
  rw [coe_appendZeroSubmonoidHom_apply, T.hα]; exact hα'

theorem appendZeroSubmonoidHom_interiorPoint : (appendZeroSubmonoidHom hQ T.T.α : Q') = ⟨Fin.append α 0, hα'.1⟩ := Subtype.ext (by rw [coe_appendZeroSubmonoidHom_apply, T.hα])

noncomputable def adjoinCompletedChart :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ToricChart p Q' T.c (AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S)) :=
  completedBaseChangeChart (Fact.out) hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T.T hQ'T (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α) (isInterior_appendZeroSubmonoidHom_interiorPoint T hQ hα')

noncomputable def toCompletedBaseChange :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    T.S →+* AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S) :=
  (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)).comp (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ))

theorem adjoinCompletedChart_definingElement : (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement = toCompletedBaseChange T hQ T.T.definingElement :=
  completedBaseChangeChart_definingElement _ _ _ _ _ _ _ _ _ _

theorem adjoinCompletedChart_interiorCharacter : (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter = toCompletedBaseChange T hQ T.T.interiorCharacter :=
  completedBaseChangeChart_interiorCharacter _ _ _ _ _ _ _ _ _ _

noncomputable def quotientToCompletedQuotient : T.S ⧸ Ideal.span {T.T.definingElement} →+* _ ⧸ Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement} :=
  Ideal.quotientMap _ (toCompletedBaseChange T hQ) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← adjoinCompletedChart_definingElement T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL]
    exact Ideal.subset_span rfl)

theorem quotientToCompletedQuotient_mk (s : T.S) : quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (toCompletedBaseChange T hQ s) :=
  rfl

noncomputable def tensorToChartQuotient : TensorSubalgebra T hQ →+* _ ⧸ Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement} :=
  tensorLift T hQ ((Ideal.Quotient.mk _).comp (monoidAlgebraLift (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ))
    ((quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).comp T.O.ι) (fun q => by
      letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
      simp only [RingHom.comp_apply]
      rw [monoidAlgebraLift_single, show subalgebraMonomial T (Multiplicative.ofAdd q) = ⟨unitMonomial e (q : Fin r → ℤ), T.emem q q.2⟩ from rfl,
        T.echi q, quotientToCompletedQuotient_mk]
      congr 1
      show baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)
        (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : T.S)) = _
      rw [includeLeft_single_map_eq_includeRight_character]; rfl)

theorem tensorToChartQuotient_tensorIncludeLeft (m : AddMonoidAlgebra ULiftInt.{u} Q') : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (tensorIncludeLeft T hQ m) =
    Ideal.Quotient.mk _ (monoidAlgebraLift (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ m) := tensorLift_tensorIncludeLeft T hQ _ _ _ m

theorem tensorToChartQuotient_tensorIncludeRight (a : A) : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (tensorIncludeRight T hQ a) =
    quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (T.O.ι a) := tensorLift_tensorIncludeRight T hQ _ _ _ a

theorem tensorToChartQuotient_tensorInteriorMonomial : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (tensorInteriorMonomial T hQ hα') =
    Ideal.Quotient.mk _ (adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter := by
  rw [tensorInteriorMonomial, tensorToChartQuotient_tensorIncludeLeft, monoidAlgebraLift_single, ToricChart.interiorCharacter]
  congr 2
  exact (appendZeroSubmonoidHom_interiorPoint T hQ hα').symm

include hQ'T in
theorem ker_tensorToAdjoin_le_ker_tensorToChartQuotient (ht : AlgebraicIndependent K (fun i => (tt i : K'))) :
    RingHom.ker (tensorToAdjoin T hQ tt) ≤ RingHom.ker (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have hx' : tensorToField T hQ tt x = 0 := congrArg Subtype.val hx
  obtain ⟨N, hN⟩ := exists_interiorMonomial_pow_mul_eq_zero_of_tensorToField T hQ hQ'T hα' tt ht x hx'
  have h1 : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (tensorInteriorMonomial T hQ hα' ^ N * x) = 0 := by rw [hN, map_zero]
  rw [map_mul, map_pow, tensorToChartQuotient_tensorInteriorMonomial, ← map_pow] at h1
  exact eq_zero_of_mk_interiorCharacter_pow_mul_eq_zero _ N _ h1

noncomputable def adjoinToChartQuotient (ht : AlgebraicIndependent K (fun i => (tt i : K'))) :
    adjoinMonomials A Q' (appendUnits e tt) →+* _ ⧸ Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement} :=
  (Ideal.Quotient.lift _ (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (fun _ hx => ker_tensorToAdjoin_le_ker_tensorToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht hx)).comp
    (RingHom.quotientKerEquivOfSurjective (tensorToAdjoin_surjective T hQ tt)).symm.toRingHom

theorem adjoinToChartQuotient_tensorToAdjoin (ht : AlgebraicIndependent K (fun i => (tt i : K'))) (x : TensorSubalgebra T hQ) :
    adjoinToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht (tensorToAdjoin T hQ tt x) = tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL x := by
  have : (RingHom.quotientKerEquivOfSurjective (tensorToAdjoin_surjective T hQ tt)).symm (tensorToAdjoin T hQ tt x) = Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
  show Ideal.Quotient.lift _ (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
    (fun _ hy => ker_tensorToAdjoin_le_ker_tensorToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht hy)
    ((RingHom.quotientKerEquivOfSurjective (tensorToAdjoin_surjective T hQ tt)).symm (tensorToAdjoin T hQ tt x)) = _
  rw [this]
  exact Ideal.Quotient.lift_mk _ _ _

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
