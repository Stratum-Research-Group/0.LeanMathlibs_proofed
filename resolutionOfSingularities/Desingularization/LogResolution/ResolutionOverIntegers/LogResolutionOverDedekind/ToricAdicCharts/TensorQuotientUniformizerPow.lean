import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeToTensorQuotient
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q') (m : ℕ)

noncomputable def uniformizerMonomial : ToricTensor T hQ := includeChart T hQ ⟨unitMonomial e α, T.emem α T.αmem⟩

noncomputable def uniformizerPowIdeal : Ideal (T.S ⧸ Ideal.span {T.T.boundaryEquation}) := Ideal.span {Ideal.Quotient.mk _ (T.T.uniformizerCharacter ^ m)}

noncomputable def toQuotientUniformizerPow : A →+* (T.S ⧸ Ideal.span {T.T.boundaryEquation}) ⧸ uniformizerPowIdeal T m := (Ideal.Quotient.mk _).comp T.O.ι

theorem toQuotientUniformizerPow_surjective : Function.Surjective (toQuotientUniformizerPow T m) := by
  intro w
  obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w0
  obtain ⟨a, z, hz⟩ := (T.O.modπ m).1 s
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ (T.O.ι a) = _
  rw [Ideal.Quotient.eq, uniformizerPowIdeal, Ideal.mem_span_singleton']
  exact ⟨-Ideal.Quotient.mk _ z, by rw [neg_mul, ← map_mul, mul_comm z (T.T.uniformizerCharacter ^ m), ← hz]; ring⟩

theorem toQuotient_zero : T.O.ι 0 = Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) T.T.boundaryEquation := by
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem toQuotient_unitMonomial_alpha : T.O.ι ⟨unitMonomial e α, T.emem α T.αmem⟩ = Ideal.Quotient.mk (Ideal.span {T.T.boundaryEquation}) T.T.uniformizerCharacter := by
  rw [T.echi ⟨α, T.αmem⟩, ToricAdicChartPair.uniformizerCharacter]
  congr 3
  exact Subtype.ext T.hα.symm

theorem includeChart_unitMonomial_alpha : includeChart T hQ ⟨unitMonomial e α, T.emem α T.αmem⟩ = uniformizerMonomial T hQ := rfl

theorem ker_toQuotientUniformizerPow_le : RingHom.ker (toQuotientUniformizerPow T m) ≤ (Ideal.span {uniformizerMonomial T hQ} ^ m).comap (includeChart T hQ) := by
  intro a ha
  rw [RingHom.mem_ker, toQuotientUniformizerPow, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, uniformizerPowIdeal, Ideal.mem_span_singleton'] at ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h1 := (T.O.modπ m).2 a ⟨z, by rw [← hw, ← map_mul, mul_comm]⟩
  rw [Ideal.mem_comap, ← includeChart_unitMonomial_alpha T hQ, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h1

noncomputable def chartToQuotientPow : T.S →+* ToricTensor T hQ ⧸ Ideal.span {uniformizerMonomial T hQ} ^ m :=
  (Ideal.quotientMap _ (includeChart T hQ) (ker_toQuotientUniformizerPow_le T hQ m)).comp
    ((RingHom.quotientKerEquivOfSurjective (toQuotientUniformizerPow_surjective T m)).symm.toRingHom.comp
      ((Ideal.Quotient.mk (uniformizerPowIdeal T m)).comp (Ideal.Quotient.mk _)))

theorem chartToQuotientPow_eq_of_toQuotient_eq (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    chartToQuotientPow T hQ m s = Ideal.Quotient.mk _ (includeChart T hQ a) := by
  have e1 : (RingHom.quotientKerEquivOfSurjective (toQuotientUniformizerPow_surjective T m)).symm
      (Ideal.Quotient.mk (uniformizerPowIdeal T m) (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk, toQuotientUniformizerPow, RingHom.comp_apply, h]
  show Ideal.quotientMap _ (includeChart T hQ) (ker_toQuotientUniformizerPow_le T hQ m)
    ((RingHom.quotientKerEquivOfSurjective (toQuotientUniformizerPow_surjective T m)).symm
      (Ideal.Quotient.mk (uniformizerPowIdeal T m) (Ideal.Quotient.mk _ s))) = _
  rw [e1, Ideal.quotientMap_mk]

noncomputable def monoidAlgebraToQuotientPow : AddMonoidAlgebra ULiftInt.{u} Q' →+* ToricTensor T hQ ⧸ Ideal.span {uniformizerMonomial T hQ} ^ m :=
  (Ideal.Quotient.mk _).comp (includeMonoidAlgebra T hQ)

theorem monoidAlgebraToQuotientPow_single_eq_chartToQuotientPow (q : Q) : monoidAlgebraToQuotientPow T hQ m (AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) 1) =
    chartToQuotientPow T hQ m (T.T.χ (Multiplicative.ofAdd q)) := by
  have h := T.echi q
  rw [chartToQuotientPow_eq_of_toQuotient_eq T hQ m _ ⟨unitMonomial e q, T.emem q q.2⟩ h]
  show Ideal.Quotient.mk _ (includeMonoidAlgebra T hQ (AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) 1)) =
    Ideal.Quotient.mk _ (includeChart T hQ ⟨unitMonomial e q, T.emem q q.2⟩)
  rw [includeMonoidAlgebra_single_inclusion]; rfl

noncomputable def tensorToQuotientPow :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
    ToricCompletedBaseChange.BaseChange Q Q' T.S →+* ToricTensor T hQ ⧸ Ideal.span {uniformizerMonomial T hQ} ^ m :=
  baseChangeLift T.T.toToricFPair (AddSubmonoid.inclusion hQ) (monoidAlgebraToQuotientPow T hQ m) (chartToQuotientPow T hQ m) (monoidAlgebraToQuotientPow_single_eq_chartToQuotientPow T hQ m)

theorem tensorToQuotientPow_baseChangeIncludeLeft (a : AddMonoidAlgebra ULiftInt.{u} Q') :
    tensorToQuotientPow T hQ m (baseChangeIncludeLeft T.T.toToricFPair (AddSubmonoid.inclusion hQ) a) = Ideal.Quotient.mk _ (includeMonoidAlgebra T hQ a) :=
  baseChangeLift_baseChangeIncludeLeft _ _ _ _ _ a

theorem tensorToQuotientPow_baseChangeIncludeRight (s : T.S) (a : A) (h : T.O.ι a = Ideal.Quotient.mk _ s) :
    tensorToQuotientPow T hQ m (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ) s) = Ideal.Quotient.mk _ (includeChart T hQ a) := by
  rw [tensorToQuotientPow, baseChangeLift_baseChangeIncludeRight, chartToQuotientPow_eq_of_toQuotient_eq T hQ m s a h]

theorem tensorToQuotientPow_boundaryEquation : tensorToQuotientPow T hQ m (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ) T.T.boundaryEquation) = 0 := by
  rw [tensorToQuotientPow_baseChangeIncludeRight T hQ m T.T.boundaryEquation 0 (toQuotient_zero T), map_zero, map_zero]

theorem tensorToQuotientPow_uniformizerCharacter_pow : tensorToQuotientPow T hQ m (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ) T.T.uniformizerCharacter) ^ m = 0 := by
  rw [tensorToQuotientPow_baseChangeIncludeRight T hQ m _ _ (toQuotient_unitMonomial_alpha T), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, includeChart_unitMonomial_alpha T hQ]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m

theorem tensorToQuotientPow_eq_zero_of_mem :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
    Ideal.span {baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ) T.T.boundaryEquation, (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ) T.T.uniformizerCharacter) ^ m} ≤
      RingHom.ker (tensorToQuotientPow T hQ m) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨RingHom.mem_ker.mpr (tensorToQuotientPow_boundaryEquation T hQ m), RingHom.mem_ker.mpr ?_⟩
  rw [map_pow]
  exact tensorToQuotientPow_uniformizerCharacter_pow T hQ m

end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q')

theorem isNoetherianRing_toricTensor (hQ'fg : Q'.FG) : IsNoetherianRing (ToricTensor T hQ) := by
  classical
  haveI := T.noeth
  letI : Algebra A (ToricTensor T hQ) := (includeChart T hQ).toAlgebra
  obtain ⟨s, hs, -⟩ := hQ'fg.exists_minimal_closure_eq
  set gens : Set (ToricTensor T hQ) := (fun v => if h : v ∈ Q' then includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨v, h⟩ 1) else 0) '' ↑s
  have hgf : gens.Finite := s.finite_toSet.image _
  have hsing : ∀ v (hv : v ∈ AddSubmonoid.closure (↑s : Set (Fin r → ℤ))),
      includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨v, hs ▸ hv⟩ 1) ∈ Algebra.adjoin A gens := by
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
    induction x using toricTensor_induction_on T hQ with
    | h0 => exact Subalgebra.zero_mem _
    | hadd x y hx hy => exact Subalgebra.add_mem _ hx hy
    | hm a b =>
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ b)
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact Subalgebra.zero_mem _
      | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
      | single q c =>
        letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
        have e1 : (AddMonoidAlgebra.single q c : AddMonoidAlgebra ULiftInt.{u} Q') = AddMonoidAlgebra.single q 1 *
            algebraMap (AddMonoidAlgebra ULiftInt.{u} Q) (AddMonoidAlgebra ULiftInt.{u} Q') (AddMonoidAlgebra.single 0 c) := by
          show _ = AddMonoidAlgebra.single q 1 * AddMonoidAlgebra.mapDomain (AddSubmonoid.inclusion hQ) (AddMonoidAlgebra.single 0 c)
          rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
        rw [e1, map_mul, algebraMap_eq_includeMonoidAlgebra]
        refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
        have hq : (q : Fin r → ℤ) ∈ AddSubmonoid.closure (↑s : Set (Fin r → ℤ)) := hs.symm ▸ q.2
        exact hsing _ hq
  haveI : Algebra.FiniteType A (ToricTensor T hQ) := ⟨Subalgebra.fg_def.mpr ⟨gens, hgf, htop⟩⟩
  exact Algebra.FiniteType.isNoetherianRing A (ToricTensor T hQ)

end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q') (hQ'T : IsToric Q')
  (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

theorem mem_span_uniformizerMonomial_pow_of_toAdjoinedChartQuotient (m : ℕ) : ∀ x : ToricTensor T hQ,
    (∃ z, toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL x =
      Ideal.Quotient.mk (Ideal.span {(adjoinedChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).boundaryEquation})
        ((adjoinedChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).uniformizerCharacter ^ m * z)) →
    x ∈ Ideal.span {uniformizerMonomial T hQ} ^ m := by
  letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
  exact mem_ideal_of_eq_mk_pow_mul _ _ _ _ (completedBaseChangeChart_boundaryEquation _ _ _ _ _ _ _ _ _).symm (completedBaseChangeChart_uniformizerCharacter _ _ _ _ _ _ _ _ _).symm m
    (baseChangeToCompletion T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)) (toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL)
    (RingHom.id _) Function.surjective_id (toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) (fun _ => rfl) _
    (tensorToQuotientPow T hQ m)
    (exists_baseChange_lift_of_tensor T.T.boundaryEquation _ (baseChangeToCompletion T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)) (baseChangeIncludeLeft T.T.toToricFPair (AddSubmonoid.inclusion hQ))
      (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ)) (toAdjoinedChart T hQ) (fun _ => rfl) (includeMonoidAlgebra T hQ) (includeChart T hQ)
      (fun P h0 hm hadd => toricTensor_induction_on T hQ (P := P) h0 hm hadd) (RingHom.id _) _ (tensorToQuotientPow T hQ m)
      (quotientToAdjoinedChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) (quotientToAdjoinedChart_mk T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) T.O.ι
      (toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) (toAdjoinedChartQuotient_includeMonoidAlgebra_eq_baseChange T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL)
      (toAdjoinedChartQuotient_includeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) (tensorToQuotientPow_baseChangeIncludeLeft T hQ m)
      (fun s a h => tensorToQuotientPow_baseChangeIncludeRight T hQ m s a h))
    (fun xr hxr => RingHom.mem_ker.mp (tensorToQuotientPow_eq_zero_of_mem T hQ m (baseChangeToCompletion_quotient_injective T.T (AddSubmonoid.inclusion hQ) m xr hxr)))

include hQ'T hToricFPairFlat hCN hRP hCR hFL in
theorem exists_one_sub_mul_uniformizerMonomial_mul_eq_zero (x : ToricTensor T hQ) (hx : toField T hQ x = 0) : ∃ y : ToricTensor T hQ, (1 - y * uniformizerMonomial T hQ) * x = 0 := by
  have hψ := toAdjoinedChartQuotient_eq_zero_of_toField_eq_zero T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL x hx
  have hmem : ∀ m : ℕ, x ∈ Ideal.span {uniformizerMonomial T hQ} ^ m := fun m =>
    mem_span_uniformizerMonomial_pow_of_toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL m x ⟨0, by rw [hψ, mul_zero, map_zero]⟩
  haveI := isNoetherianRing_toricTensor T hQ hQ'T.1
  have hx' : x ∈ (⨅ i : ℕ, (Ideal.span {uniformizerMonomial T hQ}) ^ i • ⊤ : Submodule (ToricTensor T hQ) (ToricTensor T hQ)) := by
    rw [Submodule.mem_iInf]; intro i; rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hmem i
  obtain ⟨⟨y0, hy0⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).mp hx'
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hy0
  refine ⟨y, ?_⟩
  have h1 : (y * uniformizerMonomial T hQ) * x = x := hrx
  rw [sub_mul, one_mul, h1, sub_self]

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
