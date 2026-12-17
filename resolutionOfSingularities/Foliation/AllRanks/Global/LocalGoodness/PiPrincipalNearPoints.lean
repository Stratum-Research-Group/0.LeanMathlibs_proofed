import Foliation.AllRanks.Global.LocalGoodness.GoodOnBasicOpens
import Foliation.Compat.Families.GenericTranslateExistence
import Foliation.Compat.Algebra.LocalizationAndDomination
import Foliation.AllRanks.Global.LocalGoodness.UnitsAtLocalRings

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

def chartInclusion {V : Model k K} (N : EtaleNeighborhood K V) : N.piece →+* N.etaleRing where
  toFun b := ⟨((b : K) : E), coe_mem_etaleRing N b.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem not_mem_of_isUnitIn {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {c : B}
    (hc : IsUnitIn (Desingularization.LogRegularModels.localizationAt B q) (c : K)) : c ∉ q := by
  intro hcq
  obtain ⟨b, d, hd, he⟩ := Desingularization.SemistableReduction.BallFamilies.LiftSeries.exists_eq_div_of_mem_localizationAt hq hc.2.2
  have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact q.zero_mem)
  have hcb : c * b = d := by
    apply Subtype.ext
    show (c : K) * (b : K) = (d : K)
    have : (c : K) * ((b : K) / (d : K)) = 1 := by rw [← he, mul_inv_cancel₀ hc.2.1]
    field_simp at this
    exact this
  exact hd (hcb ▸ q.mul_mem_right b hcq)

set_option maxHeartbeats 1000000 in
theorem piLocallyPrincipalNbhd : PiLocallyPrincipalNbhd K F X π := by
  intro hS V hpi N p hp
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  set B := N.piece with hBdef
  have hB : IsAffineChart B := N.isChart_piece

  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (spec B) X := by
    intro R' hR'
    obtain ⟨g, hg0, hgR⟩ := hpi R' (N.spec_piece_subset hR')
    by_contra hno
    push_neg at hno
    have hempty : {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} = (∅ : Set K) := by
      ext f; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hd, -⟩; exact hno R hR hd
    have hgmem : g ∈ pullback X π R' := by rw [hgR]; exact Submodule.subset_span rfl
    change g ∈ (Submodule.span R' {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} : Set K) at hgmem
    rw [hempty, Submodule.span_empty] at hgmem
    exact hg0 (by simpa using hgmem)
  obtain ⟨S, hSfin, hSB, -, hSgen⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX (isOpenIn_spec_self hB) hOver hπ).1 B hB subset_rfl

  set pB : Ideal B := p.comap (chartInclusion N) with hpB
  have hpBp : pB.IsPrime := Ideal.comap_isPrime _ _
  set R := Desingularization.LogRegularModels.localizationAt B pB with hRdef
  have hRspec : R ∈ spec B := ⟨pB, hpBp, rfl⟩
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hpBp
  have hRof : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf B R := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hpBp
  obtain ⟨g0, hg00, hg0R⟩ := hpi R (N.spec_piece_subset hRspec)
  have hSR : spanIn R S = spanIn R {g0} := by rw [← hSgen R hRspec, hg0R]
  obtain ⟨s0, hs0S, hs00, hs0R⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hRloc hg00 hSR

  have hden : ∀ s ∈ S, ∃ c ∈ B, IsUnitIn R c ∧ c * s ∈ spanIn B {s0} := by
    intro s hs
    have hsR : s ∈ spanIn R {s0} := by rw [← hs0R]; exact Submodule.subset_span hs
    exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_loc hRof).1 hsR
  classical
  choose! c hcB hcU hcs using hden
  set T := hSfin.toFinset with hT
  set b : K := ∏ s ∈ T, c s with hbdef
  have hbB : b ∈ B := prod_mem fun s hs => hcB s ((Set.Finite.mem_toFinset hSfin).1 hs)
  have hbU : IsUnitIn R b := isUnitIn_prod T fun s hs => hcU s ((Set.Finite.mem_toFinset hSfin).1 hs)
  have hbnot : (⟨b, hbB⟩ : B) ∉ pB := not_mem_of_isUnitIn hpBp (c := ⟨b, hbB⟩) hbU
  have hbs : ∀ s ∈ S, b * s ∈ spanIn B {s0} := by
    intro s hs
    have hsT : s ∈ T := (Set.Finite.mem_toFinset hSfin).2 hs
    rw [hbdef, ← Finset.mul_prod_erase T c hsT, mul_comm (c s), mul_assoc]
    have h1 := hcs s hs
    have hq : (∏ x ∈ T.erase s, c x) ∈ B := prod_mem fun x hx =>
      hcB x ((Set.Finite.mem_toFinset hSfin).1 (Finset.mem_of_mem_erase hx))
    have := Submodule.smul_mem (Submodule.span B {s0}) (⟨_, hq⟩ : B) h1
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hbA : chartInclusion N ⟨b, hbB⟩ ∉ p := fun h => hbnot (Ideal.mem_comap.2 h)
  refine ⟨chartInclusion N ⟨b, hbB⟩, hbA, ((s0 : K) : E), ⟨s0, hSB hs0S, fun R' hR' => by
      rw [hSgen R' hR']; exact Submodule.subset_span hs0S, rfl⟩, ?_⟩
  rintro x ⟨f, hfB, hfR, rfl⟩
  have hfS : f ∈ spanIn B S := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R' hR' => by
    rw [← hSgen R' hR']; exact hfR R' hR'
  clear hfR hfB
  have hbf : b * f ∈ spanIn B {s0} := by
    change f ∈ Submodule.span B S at hfS
    change b * f ∈ Submodule.span B {s0}
    induction hfS using Submodule.span_induction with
    | mem y hy => exact hbs y hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
      have := Submodule.smul_mem (Submodule.span B {s0}) a hy
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  change b * f ∈ Submodule.span B {s0} at hbf
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 hbf
  have hb0 : b ≠ 0 := fun h => hbnot (by rw [show (⟨b, hbB⟩ : B) = 0 from Subtype.ext h]; exact pB.zero_mem)
  have hfe : f = (β : K) * b⁻¹ * s0 := by
    rw [Subalgebra.smul_def, smul_eq_mul] at hβ
    field_simp
    rw [hβ]; ring
  refine ⟨((β : K) : E) * ((b : K) : E)⁻¹, mul_mem (KummerCharts.le_awayIn N.etaleRing _ (coe_mem_etaleRing N β.2))
    (KummerCharts.inv_mem_awayIn N.etaleRing _), ?_⟩
  rw [hfe]
  push_cast
  ring

theorem goodStarLocal_holds : GoodStarLocal K F X π := goodStarLocal_of_piLocallyPrincipalNbhd piLocallyPrincipalNbhd

end Foliation.AllRanks.Global.LocalGoodness
