import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdjoinToricChart
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α)
  {Q' : AddSubmonoid (Fin (r + l) → ℤ)} (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : IsInterior Q' (Fin.append α 0))
  (m : ℕ)

theorem tensorIncludeRight_unitMonomial : tensorIncludeRight T hQ ⟨unitMonomial e α, T.emem α T.αint.1⟩ = tensorInteriorMonomial T hQ hα' := (tensorInteriorMonomial_eq T hQ hα').symm

theorem ker_subalgebraToMonomialQuotient_le_comap : RingHom.ker (subalgebraToMonomialQuotient T m) ≤ (Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m).comap (tensorIncludeRight T hQ) := by
  intro a ha
  rw [RingHom.mem_ker, subalgebraToMonomialQuotient, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, monomialPowIdeal, Ideal.mem_span_singleton'] at ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h1 := (T.O.modπ m).2 a ⟨z, by rw [← hw, ← map_mul, mul_comm]⟩
  rw [Ideal.mem_comap, ← tensorIncludeRight_unitMonomial T hQ hα', ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h1

noncomputable def baseToTensorQuotient : T.S →+* TensorSubalgebra T hQ ⧸ Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m :=
  (Ideal.quotientMap _ (tensorIncludeRight T hQ) (ker_subalgebraToMonomialQuotient_le_comap T hQ hα' m)).comp
    ((RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm.toRingHom.comp
      ((Ideal.Quotient.mk (monomialPowIdeal T m)).comp (Ideal.Quotient.mk _)))

theorem baseToTensorQuotient_eq_mk_tensorIncludeRight (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    baseToTensorQuotient T hQ hα' m s = Ideal.Quotient.mk _ (tensorIncludeRight T hQ a) := by
  have e1 : (RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm
      (Ideal.Quotient.mk (monomialPowIdeal T m) (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk, subalgebraToMonomialQuotient, RingHom.comp_apply, h]
  show Ideal.quotientMap _ (tensorIncludeRight T hQ) (ker_subalgebraToMonomialQuotient_le_comap T hQ hα' m)
    ((RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm
      (Ideal.Quotient.mk (monomialPowIdeal T m) (Ideal.Quotient.mk _ s))) = _
  rw [e1, Ideal.quotientMap_mk]

noncomputable def monoidAlgebraToTensorQuotient : AddMonoidAlgebra ULiftInt.{u} Q' →+* TensorSubalgebra T hQ ⧸ Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m :=
  (Ideal.Quotient.mk _).comp (tensorIncludeLeft T hQ)

theorem monoidAlgebraToTensorQuotient_single_eq_character (q : Q) : monoidAlgebraToTensorQuotient T hQ hα' m (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) =
    baseToTensorQuotient T hQ hα' m (T.T.χ (Multiplicative.ofAdd q)) := by
  have h := T.echi q
  rw [baseToTensorQuotient_eq_mk_tensorIncludeRight T hQ hα' m _ ⟨unitMonomial e q, T.emem q q.2⟩ h]
  show Ideal.Quotient.mk _ (tensorIncludeLeft T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1)) =
    Ideal.Quotient.mk _ (tensorIncludeRight T hQ ⟨unitMonomial e q, T.emem q q.2⟩)
  rw [tensorIncludeLeft_single_appendZeroSubmonoidHom]; rfl

noncomputable def baseChangeToTensorQuotient :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ToricCompletedBaseChange.BaseChange Q Q' T.S →+* TensorSubalgebra T hQ ⧸ Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m :=
  baseChangeLift T.T.toToricFPair (appendZeroSubmonoidHom hQ) (monoidAlgebraToTensorQuotient T hQ hα' m) (baseToTensorQuotient T hQ hα' m) (monoidAlgebraToTensorQuotient_single_eq_character T hQ hα' m)

theorem baseChangeToTensorQuotient_baseChangeIncludeLeft (a : AddMonoidAlgebra ULiftInt.{u} Q') :
    baseChangeToTensorQuotient T hQ hα' m (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ) a) = Ideal.Quotient.mk _ (tensorIncludeLeft T hQ a) :=
  baseChangeLift_baseChangeIncludeLeft _ _ _ _ _ a

theorem baseChangeToTensorQuotient_baseChangeIncludeRight (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    baseChangeToTensorQuotient T hQ hα' m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) s) = Ideal.Quotient.mk _ (tensorIncludeRight T hQ a) := by
  rw [baseChangeToTensorQuotient, baseChangeLift_baseChangeIncludeRight, baseToTensorQuotient_eq_mk_tensorIncludeRight T hQ hα' m s a h]

theorem baseChangeToTensorQuotient_definingElement : baseChangeToTensorQuotient T hQ hα' m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.definingElement) = 0 := by
  rw [baseChangeToTensorQuotient_baseChangeIncludeRight T hQ hα' m T.T.definingElement 0 (toQuotient_zero T), map_zero, map_zero]

theorem baseChangeToTensorQuotient_interiorCharacter_pow : baseChangeToTensorQuotient T hQ hα' m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.interiorCharacter) ^ m = 0 := by
  rw [baseChangeToTensorQuotient_baseChangeIncludeRight T hQ hα' m _ _ (toQuotient_unitMonomial_interiorPoint T), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, tensorIncludeRight_unitMonomial T hQ hα']
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m

theorem baseChangeToTensorQuotient_eq_zero :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    Ideal.span {baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.definingElement, (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.interiorCharacter) ^ m} ≤
      RingHom.ker (baseChangeToTensorQuotient T hQ hα' m) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨RingHom.mem_ker.mpr (baseChangeToTensorQuotient_definingElement T hQ hα' m), RingHom.mem_ker.mpr ?_⟩
  rw [map_pow]
  exact baseChangeToTensorQuotient_interiorCharacter_pow T hQ hα' m

end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α)
  {Q' : AddSubmonoid (Fin (r + l) → ℤ)} (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q')

theorem isNoetherianRing_tensorSubalgebra (hQ'fg : Q'.FG) : IsNoetherianRing (TensorSubalgebra T hQ) := by
  classical
  haveI := T.noeth
  letI : Algebra A (TensorSubalgebra T hQ) := (tensorIncludeRight T hQ).toAlgebra
  obtain ⟨s, hs, -⟩ := hQ'fg.exists_minimal_closure_eq
  set gens : Set (TensorSubalgebra T hQ) := (fun v => if h : v ∈ Q' then tensorIncludeLeft T hQ (AddMonoidAlgebra.single ⟨v, h⟩ 1) else 0) '' ↑s
  have hgf : gens.Finite := s.finite_toSet.image _
  have hsing : ∀ v (hv : v ∈ AddSubmonoid.closure (↑s : Set (Fin (r + l) → ℤ))),
      tensorIncludeLeft T hQ (AddMonoidAlgebra.single ⟨v, hs ▸ hv⟩ 1) ∈ Algebra.adjoin A gens := by
    intro v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      apply Algebra.subset_adjoin
      refine ⟨v, hv, ?_⟩
      simp only
      rw [dif_pos (hs ▸ AddSubmonoid.subset_closure hv)]
    | zero =>
      have : (⟨0, hs ▸ AddSubmonoid.zero_mem _⟩ : Q') = 0 := rfl
      rw [this, ← AddMonoidAlgebra.one_def, map_one]; exact Subalgebra.one_mem _
    | add v w hv hw ihv ihw =>
      have : (⟨v + w, hs ▸ AddSubmonoid.add_mem _ hv hw⟩ : Q') = ⟨v, hs ▸ hv⟩ + ⟨w, hs ▸ hw⟩ := rfl
      rw [this, ← one_mul (1 : ULiftInt.{u}), ← AddMonoidAlgebra.single_mul_single, map_mul]
      exact Subalgebra.mul_mem _ ihv ihw
  have htop : Algebra.adjoin A gens = ⊤ := by
    rw [eq_top_iff]
    intro x hx0
    clear hx0
    induction x using tensorSubalgebra_induction T hQ with
    | h0 => exact Subalgebra.zero_mem _
    | hadd x y hx hy => exact Subalgebra.add_mem _ hx hy
    | hm a b =>
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ b)
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact Subalgebra.zero_mem _
      | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
      | single q c =>
        letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
        have e1 : (AddMonoidAlgebra.single q c : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
            algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 c) := by
          show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (appendZeroSubmonoidHom hQ) (AddMonoidAlgebra.single 0 c)
          rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
        rw [e1, map_mul, tensorIncludeLeft_eq_algebraMap]
        refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
        have hq : (q : Fin (r + l) → ℤ) ∈ AddSubmonoid.closure (↑s : Set (Fin (r + l) → ℤ)) := hs.symm ▸ q.2
        exact hsing _ hq
  haveI : Algebra.FiniteType A (TensorSubalgebra T hQ) := ⟨Subalgebra.fg_def.mpr ⟨gens, hgf, htop⟩⟩
  exact Algebra.FiniteType.isNoetherianRing A (TensorSubalgebra T hQ)

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ)
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) (ht : AlgebraicIndependent K (fun i => (tt i : K')))

theorem mem_span_pow_of_tensorToChartQuotient_eq_mul (m : ℕ) : ∀ x : TensorSubalgebra T hQ,
    (∃ z, tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL x =
      Ideal.Quotient.mk (Ideal.span {(adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).definingElement})
        ((adjoinCompletedChart T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).interiorCharacter ^ m * z)) →
    x ∈ Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
  exact mem_ideal_of_eq_mk_pow_mul _ _ _ _ (completedBaseChangeChart_definingElement _ _ _ _ _ _ _ _ _ _).symm (completedBaseChangeChart_interiorCharacter _ _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
    (RingHom.id _) Function.surjective_id (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (fun _ => rfl) _
    (baseChangeToTensorQuotient T hQ hα' m)
    (exists_baseChange_lift_of_tensor T.T.definingElement _ (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ))
      (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ)) (toCompletedBaseChange T hQ) (fun _ => rfl) (tensorIncludeLeft T hQ) (tensorIncludeRight T hQ)
      (fun P h0 hm hadd => tensorSubalgebra_induction T hQ (P := P) h0 hm hadd) (RingHom.id _) _ (baseChangeToTensorQuotient T hQ hα' m)
      (quotientToCompletedQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (quotientToCompletedQuotient_mk T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) T.O.ι
      (tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (tensorToChartQuotient_tensorIncludeLeft_eq_baseChange T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL)
      (tensorToChartQuotient_tensorIncludeRight T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) (baseChangeToTensorQuotient_baseChangeIncludeLeft T hQ hα' m)
      (fun s a h => baseChangeToTensorQuotient_baseChangeIncludeRight T hQ hα' m s a h))
    (fun xr hxr => RingHom.mem_ker.mp (baseChangeToTensorQuotient_eq_zero T hQ hα' m (baseChangeToCompletion_quotient_injective T.T (appendZeroSubmonoidHom hQ) m xr hxr)))

include hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht in
theorem eq_zero_of_tensorToField_eq_zero (x : TensorSubalgebra T hQ) (hx : tensorToField T hQ tt x = 0) : x = 0 := by
  have hψ : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL x = 0 :=
    ker_tensorToAdjoin_le_ker_tensorToChartQuotient T hQ hQ'T hα' tt hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL ht (RingHom.mem_ker.mpr (Subtype.ext hx))
  have hmem : ∀ m : ℕ, x ∈ Ideal.span {tensorInteriorMonomial T hQ hα'} ^ m := fun m =>
    mem_span_pow_of_tensorToChartQuotient_eq_mul T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL m x ⟨0, by rw [hψ, mul_zero, map_zero]⟩
  haveI := isNoetherianRing_tensorSubalgebra T hQ hQ'T.1
  have hx' : x ∈ (⨅ i : ℕ, (Ideal.span {tensorInteriorMonomial T hQ hα'}) ^ i • ⊤ : Submodule (TensorSubalgebra T hQ) (TensorSubalgebra T hQ)) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact hmem i
  obtain ⟨⟨y0, hy0⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).mp hx'
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hy0
  obtain ⟨N, hN⟩ := exists_interiorMonomial_pow_mul_eq_zero_of_tensorToField T hQ hQ'T hα' tt ht x hx
  have hpow : ∀ n : ℕ, (y * tensorInteriorMonomial T hQ hα') ^ n * x = x := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ, mul_assoc, show (y * tensorInteriorMonomial T hQ hα') * x = x from hrx, ih]
  rw [← hpow N, mul_pow, mul_assoc, hN, mul_zero]

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
