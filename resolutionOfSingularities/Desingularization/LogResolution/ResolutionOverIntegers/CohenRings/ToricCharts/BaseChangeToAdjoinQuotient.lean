import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeChart
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {M S0 S2 BaseChartRing R RA0 A'0 : Type*} [CommRing M] [CommRing S0] [CommRing S2] [CommRing BaseChartRing] [CommRing R]
  [CommRing RA0] [CommRing A'0]

theorem exists_baseChange_sub_eq_mk_pow_mul (F0 χ0 : S0) (F χ : S2) (m : ℕ) (ρ : R →+* S2) (iR : M →+* R) (jR : S0 →+* R) (j3 : S0 →+* S2)
    (hj3 : ∀ s, ρ (jR s) = j3 s)
    (hind : ∀ P : R → Prop, P 0 → (∀ a s, P (iR a * jR s)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x)
    (jq : S0 ⧸ Ideal.span {F0} →+* S2 ⧸ Ideal.span {F})
    (hjq : ∀ s, jq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j3 s)) (hχ : j3 χ0 = χ)
    (ιA : BaseChartRing →+* S0 ⧸ Ideal.span {F0})
    (hmod : ∀ s, ∃ a z, Ideal.Quotient.mk _ s - ιA a = Ideal.Quotient.mk _ (χ0 ^ m * z))
    (ι' : A'0 →+* S2 ⧸ Ideal.span {F}) (mu : RA0 →+* A'0) (iQ : M →+* RA0) (jA : BaseChartRing →+* RA0)
    (ψ : RA0 →+* S2 ⧸ Ideal.span {F}) (hι : ∀ x, ι' (mu x) = ψ x)
    (hψiQ : ∀ a, ψ (iQ a) = Ideal.Quotient.mk _ (ρ (iR a))) (hψjA : ∀ a, ψ (jA a) = jq (ιA a)) :
    ∀ xr : R, ∃ x : A'0, ∃ z : S2, Ideal.Quotient.mk _ (ρ xr) - ι' x = Ideal.Quotient.mk _ (χ ^ m * z) := by
  refine hind _ ⟨0, 0, by simp⟩ ?_ ?_
  · intro a s
    obtain ⟨a0, z0, hz0⟩ := hmod s
    refine ⟨mu (iQ a * jA a0), ρ (iR a) * j3 z0, ?_⟩
    have h0 : ιA a0 = Ideal.Quotient.mk _ s - Ideal.Quotient.mk _ (χ0 ^ m * z0) := by rw [← hz0]; ring
    have h1 : jq (ιA a0) = Ideal.Quotient.mk _ (j3 s) - Ideal.Quotient.mk _ (χ ^ m * j3 z0) := by
      rw [h0, map_sub, hjq, hjq, map_mul, map_pow, hχ]
    rw [hι, map_mul ψ, hψiQ, hψjA, h1, map_mul ρ, hj3]
    simp only [map_mul, map_pow]
    ring
  · rintro x y ⟨x1, z1, h1⟩ ⟨x2, z2, h2⟩
    refine ⟨x1 + x2, z1 + z2, ?_⟩
    rw [map_add, map_add, map_add, mul_add, map_add, ← h1, ← h2]
    ring

theorem exists_sub_eq_mk_pow_mul_of_baseChange_approx (F χ F1 χ1 : S2) (hF : F1 = F) (hχ : χ1 = χ) (m : ℕ) (ρ : R →+* S2) (ι' : A'0 →+* S2 ⧸ Ideal.span {F})
    (hlv : ∀ s, ∃ xr, s - ρ xr ∈ Ideal.span {F1, χ1 ^ m})
    (hR : ∀ xr : R, ∃ x : A'0, ∃ z : S2, Ideal.Quotient.mk _ (ρ xr) - ι' x = Ideal.Quotient.mk _ (χ ^ m * z)) :
    ∀ s : S2, ∃ x : A'0, ∃ z : S2, Ideal.Quotient.mk _ s - ι' x = Ideal.Quotient.mk _ (χ ^ m * z) := by
  subst hF hχ
  intro s
  obtain ⟨xr, hxr⟩ := hlv s
  obtain ⟨x, z, hz⟩ := hR xr
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hxr
  refine ⟨x, z + b, ?_⟩
  have h0 : Ideal.Quotient.mk (Ideal.span {F1}) F1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have e1 : s = ρ xr + (a * F1 + b * χ1 ^ m) := by rw [hab]; ring
  have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {F1})) e1
  rw [map_add, map_add, map_mul, map_mul, h0, mul_zero, zero_add] at h2
  rw [h2, map_mul, map_add]
  rw [map_mul] at hz
  linear_combination hz

theorem exists_baseChange_lift_of_tensor (F0 : S0) (F : S2) (ρ : R →+* S2) (iR : M →+* R) (jR : S0 →+* R) (j3 : S0 →+* S2)
    (hj3 : ∀ s, ρ (jR s) = j3 s) (iQ : M →+* RA0) (jA : BaseChartRing →+* RA0)
    (hindA : ∀ P : RA0 → Prop, P 0 → (∀ a b, P (iQ a * jA b)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x)
    (mu : RA0 →+* A'0) (J : Ideal A'0) (Θ : R →+* A'0 ⧸ J)
    (jq : S0 ⧸ Ideal.span {F0} →+* S2 ⧸ Ideal.span {F})
    (hjq : ∀ s, jq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j3 s)) (ιA : BaseChartRing →+* S0 ⧸ Ideal.span {F0})
    (ψ : RA0 →+* S2 ⧸ Ideal.span {F})
    (hψiQ : ∀ a, ψ (iQ a) = Ideal.Quotient.mk _ (ρ (iR a))) (hψjA : ∀ a, ψ (jA a) = jq (ιA a))
    (hΘiR : ∀ a, Θ (iR a) = Ideal.Quotient.mk _ (mu (iQ a)))
    (hΘjR : ∀ s a, ιA a = Ideal.Quotient.mk _ s → Θ (jR s) = Ideal.Quotient.mk _ (mu (jA a))) :
    ∀ xa : RA0, ∃ xr : R, Ideal.Quotient.mk _ (ρ xr) = ψ xa ∧ Θ xr = Ideal.Quotient.mk _ (mu xa) := by
  refine hindA _ ⟨0, by simp, by simp⟩ ?_ ?_
  · intro a b
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ιA b)
    refine ⟨iR a * jR s, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, hψiQ, hψjA, ← hs, hjq, hj3]
    · rw [map_mul, map_mul, map_mul, hΘiR, hΘjR s b hs.symm]
  · rintro x y ⟨x1, h1, h1'⟩ ⟨x2, h2, h2'⟩
    exact ⟨x1 + x2, by rw [map_add, map_add, h1, h2, map_add], by rw [map_add, h1', h2', map_add, map_add]⟩

theorem mem_ideal_of_eq_mk_pow_mul (F χ F1 χ1 : S2) (hF : F1 = F) (hχ : χ1 = χ) (m : ℕ) (ρ : R →+* S2) (ι' : A'0 →+* S2 ⧸ Ideal.span {F})
    (mu : RA0 →+* A'0) (hmu : Function.Surjective mu) (ψ : RA0 →+* S2 ⧸ Ideal.span {F}) (hι : ∀ x, ι' (mu x) = ψ x)
    (J : Ideal A'0) (Θ : R →+* A'0 ⧸ J)
    (hA2 : ∀ xa : RA0, ∃ xr : R, Ideal.Quotient.mk _ (ρ xr) = ψ xa ∧ Θ xr = Ideal.Quotient.mk _ (mu xa))
    (hkill : ∀ xr, ρ xr ∈ Ideal.span {F1, χ1 ^ m} → Θ xr = 0) :
    ∀ x : A'0, (∃ z : S2, ι' x = Ideal.Quotient.mk _ (χ ^ m * z)) → x ∈ J := by
  subst hF hχ
  rintro x ⟨z, hz⟩
  obtain ⟨xa, rfl⟩ := hmu x
  obtain ⟨xr, h1, h2⟩ := hA2 xa
  rw [hι, ← h1, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hz
  obtain ⟨w, hw⟩ := hz
  have h3 : ρ xr ∈ Ideal.span {F1, χ1 ^ m} :=
    Ideal.mem_span_pair.mpr ⟨w, z, by linear_combination hw⟩
  have h4 := hkill xr h3
  rw [h4] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2.symm

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ) (m : ℕ)

noncomputable def interiorUnitMonomial : adjoinMonomials A Q' (appendUnits e tt) :=
  ⟨unitMonomial (appendUnits e tt) (Fin.append α 0), Algebra.subset_adjoin (Or.inr ⟨_, hα'.1, rfl⟩)⟩

noncomputable def subalgebraToAdjoin : A →+* adjoinMonomials A Q' (appendUnits e tt) := (tensorToAdjoin T hQ tt).comp (tensorIncludeRight T hQ)

theorem coe_subalgebraToAdjoin (a : A) : ((subalgebraToAdjoin T hQ tt a : adjoinMonomials A Q' (appendUnits e tt)) : K') = algebraMap K K' (a : K) := tensorToField_tensorIncludeRight T hQ tt a

theorem subalgebraToAdjoin_unitMonomial_interiorPoint : subalgebraToAdjoin T hQ tt ⟨unitMonomial e α, T.emem α T.αint.1⟩ = interiorUnitMonomial hα' tt :=
  Subtype.ext (by
    rw [coe_subalgebraToAdjoin]
    show _ = unitMonomial (appendUnits e tt) (Fin.append α 0)
    rw [unitMonomial_appendUnits_append_zero])

noncomputable def monomialPowIdeal : Ideal (T.S ⧸ Ideal.span {T.T.definingElement}) := Ideal.span {Ideal.Quotient.mk _ (T.T.interiorCharacter ^ m)}

noncomputable def subalgebraToMonomialQuotient : A →+* (T.S ⧸ Ideal.span {T.T.definingElement}) ⧸ monomialPowIdeal T m := (Ideal.Quotient.mk _).comp T.O.ι

theorem subalgebraToMonomialQuotient_surjective : Function.Surjective (subalgebraToMonomialQuotient T m) := by
  intro w
  obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w0
  obtain ⟨a, z, hz⟩ := (T.O.modπ m).1 s
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ (T.O.ι a) = _
  rw [Ideal.Quotient.eq, monomialPowIdeal, Ideal.mem_span_singleton']
  exact ⟨-Ideal.Quotient.mk _ z, by rw [neg_mul, ← map_mul, mul_comm z (T.T.interiorCharacter ^ m), ← hz]; ring⟩

theorem ker_subalgebraToMonomialQuotient_le : RingHom.ker (subalgebraToMonomialQuotient T m) ≤ (Ideal.span {interiorUnitMonomial hα' tt} ^ m).comap (subalgebraToAdjoin T hQ tt) := by
  intro a ha
  rw [RingHom.mem_ker, subalgebraToMonomialQuotient, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, monomialPowIdeal, Ideal.mem_span_singleton'] at ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h1 := (T.O.modπ m).2 a ⟨z, by rw [← hw, ← map_mul, mul_comm]⟩
  rw [Ideal.mem_comap, ← subalgebraToAdjoin_unitMonomial_interiorPoint T hQ hα' tt, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h1

noncomputable def baseToAdjoinQuotient : T.S →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {interiorUnitMonomial hα' tt} ^ m :=
  (Ideal.quotientMap _ (subalgebraToAdjoin T hQ tt) (ker_subalgebraToMonomialQuotient_le T hQ hα' tt m)).comp
    ((RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm.toRingHom.comp
      ((Ideal.Quotient.mk (monomialPowIdeal T m)).comp (Ideal.Quotient.mk _)))

theorem baseToAdjoinQuotient_eq_mk_subalgebraToAdjoin (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    baseToAdjoinQuotient T hQ hα' tt m s = Ideal.Quotient.mk _ (subalgebraToAdjoin T hQ tt a) := by
  have e1 : (RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm
      (Ideal.Quotient.mk (monomialPowIdeal T m) (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk, subalgebraToMonomialQuotient, RingHom.comp_apply, h]
  show Ideal.quotientMap _ (subalgebraToAdjoin T hQ tt) (ker_subalgebraToMonomialQuotient_le T hQ hα' tt m)
    ((RingHom.quotientKerEquivOfSurjective (subalgebraToMonomialQuotient_surjective T m)).symm
      (Ideal.Quotient.mk (monomialPowIdeal T m) (Ideal.Quotient.mk _ s))) = _
  rw [e1, Ideal.quotientMap_mk]

noncomputable def monoidAlgebraToAdjoinQuotient : AddMonoidAlgebra ULiftInt.{u} Q' →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {interiorUnitMonomial hα' tt} ^ m :=
  (Ideal.Quotient.mk _).comp ((tensorToAdjoin T hQ tt).comp (tensorIncludeLeft T hQ))

theorem monoidAlgebraToAdjoinQuotient_single_eq_baseToAdjoin (q : Q) : monoidAlgebraToAdjoinQuotient T hQ hα' tt m (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1) =
    baseToAdjoinQuotient T hQ hα' tt m (T.T.χ (Multiplicative.ofAdd q)) := by
  have h := T.echi q
  rw [baseToAdjoinQuotient_eq_mk_subalgebraToAdjoin T hQ hα' tt m _ ⟨unitMonomial e q, T.emem q q.2⟩ h]
  show Ideal.Quotient.mk _ (tensorToAdjoin T hQ tt (tensorIncludeLeft T hQ (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) 1))) =
    Ideal.Quotient.mk _ (tensorToAdjoin T hQ tt (tensorIncludeRight T hQ ⟨unitMonomial e q, T.emem q q.2⟩))
  rw [tensorIncludeLeft_single_appendZeroSubmonoidHom]; rfl

noncomputable def baseChangeToAdjoinQuotient :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ToricCompletedBaseChange.BaseChange Q Q' T.S →+* adjoinMonomials A Q' (appendUnits e tt) ⧸ Ideal.span {interiorUnitMonomial hα' tt} ^ m :=
  baseChangeLift T.T.toToricFPair (appendZeroSubmonoidHom hQ) (monoidAlgebraToAdjoinQuotient T hQ hα' tt m) (baseToAdjoinQuotient T hQ hα' tt m) (monoidAlgebraToAdjoinQuotient_single_eq_baseToAdjoin T hQ hα' tt m)

theorem baseChangeToAdjoinQuotient_baseChangeIncludeLeft (a : AddMonoidAlgebra ULiftInt.{u} Q') :
    baseChangeToAdjoinQuotient T hQ hα' tt m (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ) a) = Ideal.Quotient.mk _ (tensorToAdjoin T hQ tt (tensorIncludeLeft T hQ a)) :=
  baseChangeLift_baseChangeIncludeLeft _ _ _ _ _ a

theorem baseChangeToAdjoinQuotient_baseChangeIncludeRight (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    baseChangeToAdjoinQuotient T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) s) = Ideal.Quotient.mk _ (tensorToAdjoin T hQ tt (tensorIncludeRight T hQ a)) := by
  rw [baseChangeToAdjoinQuotient, baseChangeLift_baseChangeIncludeRight, baseToAdjoinQuotient_eq_mk_subalgebraToAdjoin T hQ hα' tt m s a h]; rfl

theorem toQuotient_zero : T.O.ι 0 = Ideal.Quotient.mk (Ideal.span {T.T.definingElement}) T.T.definingElement := by
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem toQuotient_unitMonomial_interiorPoint : T.O.ι ⟨unitMonomial e α, T.emem α T.αint.1⟩ = Ideal.Quotient.mk (Ideal.span {T.T.definingElement}) T.T.interiorCharacter := by
  rw [T.echi ⟨α, T.αint.1⟩, ToricChart.interiorCharacter]
  congr 3
  exact Subtype.ext T.hα.symm

theorem baseChangeToAdjoinQuotient_definingElement : baseChangeToAdjoinQuotient T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.definingElement) = 0 := by
  rw [baseChangeToAdjoinQuotient_baseChangeIncludeRight T hQ hα' tt m T.T.definingElement 0 (toQuotient_zero T), map_zero, map_zero, map_zero]

theorem baseChangeToAdjoinQuotient_interiorCharacter_pow : baseChangeToAdjoinQuotient T hQ hα' tt m (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.interiorCharacter) ^ m = 0 := by
  rw [baseChangeToAdjoinQuotient_baseChangeIncludeRight T hQ hα' tt m _ _ (toQuotient_unitMonomial_interiorPoint T), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  show (subalgebraToAdjoin T hQ tt ⟨unitMonomial e α, T.emem α T.αint.1⟩) ^ m ∈ _
  rw [subalgebraToAdjoin_unitMonomial_interiorPoint]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m

theorem baseChangeToAdjoinQuotient_eq_zero_of_mem_span :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    Ideal.span {baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.definingElement, (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ) T.T.interiorCharacter) ^ m} ≤
      RingHom.ker (baseChangeToAdjoinQuotient T hQ hα' tt m) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨RingHom.mem_ker.mpr (baseChangeToAdjoinQuotient_definingElement T hQ hα' tt m), RingHom.mem_ker.mpr ?_⟩
  rw [map_pow]
  exact baseChangeToAdjoinQuotient_interiorCharacter_pow T hQ hα' tt m

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : SubalgebraToricChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) (tt : Fin l → K'ˣ)
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) (ht : AlgebraicIndependent K (fun i => (tt i : K')))

theorem tensorToChartQuotient_tensorIncludeLeft_eq_baseChange (m : AddMonoidAlgebra ULiftInt.{u} Q') : tensorToChartQuotient T hQ hQ'T hα' hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (tensorIncludeLeft T hQ m) =
    Ideal.Quotient.mk _ (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α) (baseChangeIncludeLeft T.T.toToricFPair (appendZeroSubmonoidHom hQ) m)) := by
  rw [tensorToChartQuotient_tensorIncludeLeft]
  congr 1
  exact congrArg (fun F : AddMonoidAlgebra ULiftInt.{u} Q' →+* _ => F m)
    (monoidAlgebraLift_completedBaseChangeChart_character (Fact.out) hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T.T hQ'T (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α) (isInterior_appendZeroSubmonoidHom_interiorPoint T hQ hα'))

end
end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
