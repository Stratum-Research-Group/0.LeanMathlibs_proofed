import Mathlib
import Foliation.AllRanks.Global.Stages.DominationOfLocalRings
import Foliation.AllRanks.Global.Stages.ValuationExtensionConjugacy
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem existsFibrePrimeOverCentres : ExistsFibrePrimeOverCentres.{u} := by
  intro k E _ _ _ hk hE K hKE R _ hRic hRfr B B' hKB hKB' hfin hfin' Q Q' hQ hQ' M M' hM hM' hBM hBM'
  classical
  haveI : IsScalarTower R K E := inferInstance
  have hRE : ∀ r : R, algebraMap R E r = ((r : K) : E) := fun _ => rfl
  haveI : IsAlgClosure K E := ⟨hE, hKE⟩
  haveI : Normal K E := IsAlgClosure.normal K E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set LB := IntermediateField.adjoin K (B : Set E)
  set LB' := IntermediateField.adjoin K (B' : Set E)
  haveI : FiniteDimensional K LB := hfin
  haveI : FiniteDimensional K LB' := hfin'
  haveI : FiniteDimensional K (LB ⊔ LB' : IntermediateField K E) := IntermediateField.finiteDimensional_sup LB LB'
  haveI : Algebra.IsSeparable K (LB ⊔ LB' : IntermediateField K E) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨N, hLN, hGal, hFinN⟩ : ∃ N : IntermediateField K E, (LB ⊔ LB') ≤ N ∧ IsGalois K N ∧ FiniteDimensional K N :=
    ⟨IntermediateField.normalClosure K (LB ⊔ LB' : IntermediateField K E) E, IntermediateField.le_normalClosure _,
      inferInstance, inferInstance⟩
  haveI : IsScalarTower R K N := inferInstance
  haveI : IsScalarTower R N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have lift : ∀ (L0 : IntermediateField k E), (∀ x : K, (x : E) ∈ L0) → (∀ x ∈ L0, x ∈ N) →
      ∀ (M0 : Ideal (integralClosureIn K R L0)), M0.IsMaximal → ∃ Mt : Ideal (integralClosure R N), Mt.IsMaximal ∧
        ∀ (y : integralClosure R N) (x : integralClosureIn K R L0), ((y : N) : E) = x → (x ∈ M0 ↔ y ∈ Mt) := by
    intro L0 hKL0 hL0N M0 hM0
    have hxI : ∀ (x : E) (hx : x ∈ integralClosureIn K R L0), IsIntegral R (⟨x, hL0N x hx.2⟩ : N) := by
      intro x hx
      exact (isIntegral_algHom_iff (N.val.restrictScalars R) Subtype.val_injective).1 (isIntegral_of_isIntegral_toE K R hRE hx.1)
    let φ : integralClosureIn K R L0 →+* integralClosure R N :=
      { toFun := fun x => ⟨⟨x, hL0N x x.2.2⟩, hxI x x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hφi : Function.Injective φ := fun x y h => Subtype.ext (congrArg (fun z : integralClosure R N => ((z : N) : E)) h)
    have hρ : ∀ r : R, algebraMap R E r ∈ integralClosureIn K R L0 := fun r =>
      ⟨by
        have e : algebraMap R E r = algebraMap (Statement.mapToExtension K R) E ⟨((r : K) : E), ⟨(r : K), r.2, rfl⟩⟩ := rfl
        rw [e]; exact isIntegral_algebraMap, hKL0 (r : K)⟩
    letI : Algebra R (integralClosureIn K R L0) := ((algebraMap R E).codRestrict _ hρ).toAlgebra
    letI : Algebra (integralClosureIn K R L0) (integralClosure R N) := φ.toAlgebra
    haveI : IsScalarTower R (integralClosureIn K R L0) (integralClosure R N) :=
      IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
    haveI : Algebra.IsIntegral (integralClosureIn K R L0) (integralClosure R N) :=
      ⟨fun y => (Algebra.IsIntegral.isIntegral (R := R) y).tower_top⟩
    obtain ⟨Mt, hMt, hMtc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure R N) M0 (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have : x = 0 := hφi ((show φ x = 0 from hx).trans (map_zero φ).symm)
      rw [this]; exact M0.zero_mem)
    refine ⟨Mt, hMt, fun y x hyx => ?_⟩
    have hy : y = φ x := Subtype.ext (Subtype.ext hyx)
    rw [← hMtc, Ideal.mem_comap, hy]; rfl
  have hBN : ∀ x ∈ IntermediateField.adjoin k (B : Set E), x ∈ N := fun x hx => by
    have h1 : IntermediateField.adjoin k (B : Set E) ≤ LB.restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun b hb => IntermediateField.subset_adjoin K _ hb)
    exact hLN (le_sup_left (a := LB) (b := LB') (h1 hx))
  have hBN' : ∀ x ∈ IntermediateField.adjoin k (B' : Set E), x ∈ N := fun x hx => by
    have h1 : IntermediateField.adjoin k (B' : Set E) ≤ LB'.restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun b hb => IntermediateField.subset_adjoin K _ hb)
    exact hLN (le_sup_right (a := LB) (b := LB') (h1 hx))
  obtain ⟨Mt, hMt, hMtM⟩ := lift _ hKB hBN M hM
  obtain ⟨Mt', hMt', hMtM'⟩ := lift _ hKB' hBN' M' hM'
  obtain ⟨V, hRV, hmV⟩ := Ideal.image_subset_nonunits_valuationSubring (K := K) (A := R.toSubring)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hVR : ∀ r : R, algebraMap R K r ∈ V := fun r => hRV r.2
  have hVm : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r ∈ V.nonunits := fun r hr => hmV ⟨r, hr, rfl⟩
  haveI := hMt; haveI := hMt'
  obtain ⟨W, σ, hW1, hW2, hW3⟩ := exists_valuationSubring_and_algEquiv_centred_at_two_maximal (R := R) (K := K) (N := N) (E := E) V hVR hVm Mt Mt'
  have hRW : ∀ r : R, algebraMap R E r ∈ W := fun r => by
    have h := hVR r
    rw [← hW1, ValuationSubring.mem_comap] at h; exact h
  have hintW : ∀ x : E, IsIntegral R x → x ∈ W := fun x hx => mem_valuationSubring_of_isIntegral W hRW hx
  have hyI : ∀ (L0 : IntermediateField k E) (hL0N : ∀ x ∈ L0, x ∈ N) (s : integralClosureIn K R L0),
      IsIntegral R (⟨(s : E), hL0N s s.2.2⟩ : N) := fun L0 hL0N s =>
    (isIntegral_algHom_iff (N.val.restrictScalars R) Subtype.val_injective).1 (isIntegral_of_isIntegral_toE K R hRE s.2.1)

  have hdB := dominates_of_locE_eq B (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) Q M hBM W
    (fun s => hintW _ (isIntegral_of_isIntegral_toE K R hRE s.2.1))
    (fun s => (hMtM ⟨⟨(s : E), hBN s s.2.2⟩, hyI _ hBN s⟩ s rfl).trans (hW2 _))

  let W' := W.comap σ.toRingEquiv.toRingHom
  have hdB' := dominates_of_locE_eq B' (integralClosureIn K R (IntermediateField.adjoin k (B' : Set E))) Q' M' hBM' W'
    (fun s => by
      show σ (s : E) ∈ W
      exact hintW _ ((isIntegral_of_isIntegral_toE K R hRE s.2.1).map (σ.toAlgHom.restrictScalars R)))
    (fun s => (hMtM' ⟨⟨(s : E), hBN' s s.2.2⟩, hyI _ hBN' s⟩ s rfl).trans
      ((hW3 _).trans (mem_nonunits_comap_ringEquiv W σ.toRingEquiv (s : E)).symm))

  have hadj : ∀ x ∈ Algebra.adjoin k ((B : Set E) ∪ autImage K σ B'), x ∈ W := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨b, hb, rfl⟩
      · exact hdB.1 ⟨y, hy⟩
      · exact hdB'.1 ⟨b, hb⟩
    | algebraMap c =>
      have : algebraMap k E c = algebraMap R E (algebraMap k R c) := rfl
      rw [this]; exact hRW _
    | add a b _ _ ha hb => exact W.add_mem _ _ ha hb
    | mul a b _ _ ha hb => exact W.mul_mem _ _ ha hb
  have hfib : ∀ x ∈ fibreProductNormalization K B B' σ, x ∈ W := fun x hx =>
    mem_valuationSubring_of_isIntegral W (R := Algebra.adjoin k ((B : Set E) ∪ autImage K σ B')) (fun a => hadj a a.2) hx.1
  let ρF : fibreProductNormalization K B B' σ →+* W :=
    { toFun := fun x => ⟨x, hfib x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hBF : ∀ b ∈ B, b ∈ fibreProductNormalization K B B' σ := fun b hb =>
    subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inl hb))
  have hBF' : ∀ b ∈ autImage K σ B', b ∈ fibreProductNormalization K B B' σ := fun b hb =>
    subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hb))
  have hP : ∀ x : fibreProductNormalization K B B' σ, x ∈ (IsLocalRing.maximalIdeal W).comap ρF ↔ (x : E) ∈ W.nonunits := fun x => by
    rw [Ideal.mem_comap, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h => ⟨hfib x x.2, h⟩, fun ⟨_, h⟩ => h⟩
  refine ⟨σ, (IsLocalRing.maximalIdeal W).comap ρF, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨⟨y, hyF⟩, hyP, rfl⟩, hyB⟩
      exact ⟨⟨y, hyB⟩, (hdB.2 ⟨y, hyB⟩).2 ((hP ⟨y, hyF⟩).1 hyP), rfl⟩
    · rintro ⟨⟨y, hyB⟩, hyQ, rfl⟩
      exact ⟨⟨⟨y, hBF y hyB⟩, (hP _).2 ((hdB.2 ⟨y, hyB⟩).1 hyQ), rfl⟩, hyB⟩
  · ext x
    constructor
    · rintro ⟨⟨⟨y, hyF⟩, hyP, rfl⟩, ⟨b, hb, hby⟩⟩
      refine ⟨b, ⟨⟨b, hb⟩, ?_, rfl⟩, hby⟩
      have h1 := (hP ⟨y, hyF⟩).1 hyP
      rw [← hby] at h1
      exact (hdB'.2 ⟨b, hb⟩).2 ((mem_nonunits_comap_ringEquiv W σ.toRingEquiv b).2 h1)
    · rintro ⟨_, ⟨⟨b, hb⟩, hbQ, rfl⟩, rfl⟩
      have hσb : σ b ∈ autImage K σ B' := ⟨b, hb, rfl⟩
      refine ⟨⟨⟨σ b, hBF' _ hσb⟩, (hP _).2 ?_, rfl⟩, hσb⟩
      exact (mem_nonunits_comap_ringEquiv W σ.toRingEquiv b).1 ((hdB'.2 ⟨b, hb⟩).1 hbQ)

end Foliation.AllRanks.Global.Stages
