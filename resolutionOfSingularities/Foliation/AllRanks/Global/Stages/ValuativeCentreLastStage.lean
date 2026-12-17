import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationCentreOnBlowup

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem valuationContainsLastChart : ValuationContainsLastChart.{u} := by
  intro k E _ _ _ hk hE K hKE l Ys cs hnbl hpts hcsfg ι B hKB hfin hcov hz W hW0
  classical
  have chain : ∀ i, i ≤ l → ∃ R ∈ Ys i, DominatesPoint K W R := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨R, hR, h1, h2⟩ := hW0; exact ⟨R, hR, h1, h2⟩
    | succ i ih =>
      intro hi
      obtain ⟨R, hRY, hRd⟩ := ih (by omega)
      obtain ⟨S, hS0, hcS⟩ := hcsfg i (by omega) R hRY
      obtain ⟨R', hR', hd'⟩ := exists_dominated_point_nbl K W (Ys i) (cs i) R hRY hRd S hS0 hcS
      rw [hnbl i (by omega)]
      exact ⟨R', hR', hd'⟩
  obtain ⟨R, hRl, hdl⟩ := chain l le_rfl
  obtain ⟨hRloc, hRic, hRfr⟩ := hpts l le_rfl R hRl
  obtain ⟨a, Q, hQ, hlies⟩ := hcov R hRl
  obtain ⟨M, hM, hloc'⟩ := hz a Q hQ R hRl hlies
  haveI := hRloc
  haveI := hM
  haveI : IsScalarTower R K E := inferInstance
  have hRE : ∀ r : R, algebraMap R E r = ((r : K) : E) := fun _ => rfl
  haveI : IsAlgClosure K E := ⟨hE, hKE⟩
  haveI : Normal K E := IsAlgClosure.normal K E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set LB := IntermediateField.adjoin K (B a : Set E)
  haveI : FiniteDimensional K LB := hfin a
  haveI : Algebra.IsSeparable K LB := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨N, hLN, hGal, hFinN⟩ : ∃ N : IntermediateField K E, LB ≤ N ∧ IsGalois K N ∧ FiniteDimensional K N :=
    ⟨IntermediateField.normalClosure K LB E, IntermediateField.le_normalClosure _, inferInstance, inferInstance⟩
  haveI : IsScalarTower R K N := inferInstance
  haveI : IsScalarTower R N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hBN : ∀ x ∈ IntermediateField.adjoin k (B a : Set E), x ∈ N := fun x hx => by
    have h1 : IntermediateField.adjoin k (B a : Set E) ≤ LB.restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun b hb => IntermediateField.subset_adjoin K _ hb)
    exact hLN (h1 hx)
  have hxI : ∀ (x : E) (hx : x ∈ integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))), IsIntegral R (⟨x, hBN x hx.2⟩ : N) := by
    intro x hx
    exact (isIntegral_algHom_iff (N.val.restrictScalars R) Subtype.val_injective).1 (isIntegral_of_isIntegral_toE K R hRE hx.1)
  let φ : integralClosureIn K R (IntermediateField.adjoin k (B a : Set E)) →+* integralClosure R N :=
    { toFun := fun x => ⟨⟨x, hBN x x.2.2⟩, hxI x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφi : Function.Injective φ := fun x y h => Subtype.ext (congrArg (fun z : integralClosure R N => ((z : N) : E)) h)
  have hρ : ∀ r : R, algebraMap R E r ∈ integralClosureIn K R (IntermediateField.adjoin k (B a : Set E)) := fun r =>
    ⟨by
      have e : algebraMap R E r = algebraMap (Statement.mapToExtension K R) E ⟨((r : K) : E), ⟨(r : K), r.2, rfl⟩⟩ := rfl
      rw [e]; exact isIntegral_algebraMap, hKB a (r : K)⟩
  letI : Algebra R (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))) := ((algebraMap R E).codRestrict _ hρ).toAlgebra
  letI : Algebra (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))) (integralClosure R N) := φ.toAlgebra
  haveI : IsScalarTower R (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))) (integralClosure R N) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  haveI : Algebra.IsIntegral (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))) (integralClosure R N) :=
    ⟨fun y => (Algebra.IsIntegral.isIntegral (R := R) y).tower_top⟩
  obtain ⟨Mt, hMt, hMtc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure R N) M (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := hφi ((show φ x = 0 from hx).trans (map_zero φ).symm)
    rw [this]; exact M.zero_mem)
  haveI := hMt
  have hRW : ∀ r : R, algebraMap R E r ∈ W := fun r => hdl.1 _ r.2
  have hRm : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R E r ∈ W.nonunits := by
    intro r hr
    apply hdl.2
    refine ⟨r.2, fun hU => ?_⟩
    obtain ⟨_, hx0, hxi⟩ := hU
    apply (IsLocalRing.mem_maximalIdeal _).1 hr
    exact ⟨⟨r, ⟨(r : K)⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_centre_eq_maximal (R := R) (K := K) (N := N) (E := E) W hRW hRm Mt
  refine ⟨a, σ, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hbloc : b ∈ locE (B a) Q := Algebra.subset_adjoin (Or.inl hb)
  rw [hloc'] at hbloc
  obtain ⟨x, t, ht, hbxt⟩ := exists_eq_div_of_mem_locE _ M inferInstance hbloc
  have hint : ∀ z : integralClosureIn K R (IntermediateField.adjoin k (B a : Set E)), σ (z : E) ∈ W := fun z =>
    mem_valuationSubring_of_isIntegral W hRW ((isIntegral_of_isIntegral_toE K R hRE z.2.1).map (σ.toAlgHom.restrictScalars R))
  have htnu : σ (t : E) ∉ W.nonunits := by
    intro h
    apply ht
    have h1 : φ t ∈ Mt := (hσ (φ t)).2 h
    rw [← hMtc, Ideal.mem_comap]; exact h1
  have htW := inv_mem_of_not_mem_nonunits (hint t) htnu
  show (σ.toAlgHom.restrictScalars k) b ∈ W
  show σ b ∈ W
  rw [hbxt, map_div₀, div_eq_mul_inv]
  exact W.mul_mem _ _ (hint x) htW.2

end Foliation.AllRanks.Global.Stages
