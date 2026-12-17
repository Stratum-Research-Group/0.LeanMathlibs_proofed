import Foliation.AllRanks.Global.Assembly.LocalizationOffBoundary
import Foliation.AllRanks.Global.InvariantIdeals.HeightOneValuations
import Foliation.AllRanks.Global.LocalGoodness.LogTangentGenericRank

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

open Assembly

set_option maxHeartbeats 1000000 in

theorem chart_localization_eq_of_boundary_not_mem (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k]
    [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq) (H : FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x)
    (p : Ideal Bq) [hp : p.IsPrime] (hpf : ¬ ∃ a ∈ p, (a : E) = (f : E)) :
    ∃ Pr : Ideal D, Pr.IsPrime ∧ f ∉ Pr ∧ (∀ d : D, d ∈ Pr ↔ ∃ b ∈ p, (b : E) = d) ∧
      localizationAt Bq p = localizationAt D Pr := by
  obtain ⟨hR, hP, hK, -, -, hDi, -, -, hDK, hf0, hσ, hsm, -, -, hDB, -, -, hloc, -, -⟩ := H
  let ι : D →+* Bq := (Subalgebra.inclusion hDB).toRingHom
  let Pr : Ideal D := p.comap ι
  haveI hPr : Pr.IsPrime := Ideal.comap_isPrime ι p
  have hfPr : f ∉ Pr := fun h => hpf ⟨ι f, h, rfl⟩
  have hiff : ∀ d : D, d ∈ Pr ↔ ∃ b ∈ p, (b : E) = d := by
    intro d
    constructor
    · intro h; exact ⟨ι d, h, rfl⟩
    · rintro ⟨b, hb, he⟩
      have : ι d = b := Subtype.ext he.symm
      show ι d ∈ p
      rw [this]; exact hb
  obtain ⟨-, hdom⟩ := resolvedLocalRingsIsoOffDivisor R hR P hP k E K hK D hD hDi hDK f hf0 hσ Pr hPr hfPr (hsm Pr hPr hfPr)
    (localizationAt D Pr) (Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet D Pr)
  have hmemB := hloc _ ⟨p, hp, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq p⟩
  have hsub : ((localizationAt D Pr : Subalgebra k E) : Set E) ⊆ (localizationAt Bq p : Set E) := by
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet]
    rintro z ⟨a, b, hb, rfl⟩
    exact ⟨ι a, ι b, hb, rfl⟩
  refine ⟨Pr, hPr, hfPr, hiff, hdom _ hmemB ⟨hsub, fun z hz => ?_⟩⟩
  constructor
  · rintro (h0 | hinv)
    · exact Or.inl h0
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    right
    have hz' : z ∈ ((localizationAt D Pr : Subalgebra k E) : Set E) := hz
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at hz'
    obtain ⟨a, b, hb, rfl⟩ := hz'
    have ha0 : (a : E) ≠ 0 := fun h => hz0 (by rw [h, zero_div])
    have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact Pr.zero_mem)
    have haP : a ∈ Pr := by
      by_contra ha
      apply hinv
      have : ((a : E) / b)⁻¹ ∈ ((localizationAt D Pr : Subalgebra k E) : Set E) := by
        rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, inv_div]; exact ⟨b, a, ha, rfl⟩
      exact this
    intro h
    have h' : ((a : E) / b)⁻¹ ∈ ((localizationAt Bq p : Subalgebra k E) : Set E) := h
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, inv_div] at h'
    obtain ⟨c, s, hs, hcs⟩ := h'
    have hs0 : (s : E) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)
    have hE : (b : E) * s = a * c := by
      field_simp at hcs
      linear_combination hcs
    have hB : ι b * s = ι a * c := Subtype.ext (by push_cast; exact hE)
    have hm : ι b * s ∈ p := by rw [hB]; exact Ideal.mul_mem_right _ _ haP
    rcases hp.mem_or_mem hm with h1 | h1
    · exact hb h1
    · exact hs h1
  · rintro (h0 | hinv)
    · exact Or.inl h0
    · exact Or.inr fun h => hinv (hsub h)

theorem boundaryElement_ne_zero {k E : Type u} [Field k] [Field E] [Algebra k E] (D Bq : Subalgebra k E) (f : D) (hf0 : f ≠ 0)
    {r : ℕ} (x : Fin r → Bq) (hT1 : ∀ Q : Ideal Bq, Q.IsPrime → ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, x l ∈ Q))
    (l : Fin r) : ((x l : Bq) : E) ≠ 0 := by
  have hf0E : ((f : D) : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
  intro h0
  have hxl : x l = 0 := Subtype.ext h0
  have hbot : (⊥ : Ideal Bq).IsPrime := Ideal.isPrime_bot
  obtain ⟨a, ha, hae⟩ := (hT1 ⊥ hbot).2 ⟨l, by rw [hxl]; exact Submodule.zero_mem _⟩
  rw [Ideal.mem_bot.1 ha] at hae
  exact hf0E (by rw [← hae]; rfl)

set_option maxHeartbeats 1000000 in

theorem affinePiece_isIntegrallyClosed (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k]
    [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq) (H : FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x) :
    ∀ z ∈ InvariantIdeals.fractionFieldIn Bq, _root_.IsIntegral Bq z → z ∈ Bq := by
  obtain ⟨hR, hP, hK, -, -, hDi, -, -, hDK, hf0, hσ, -, -, -, -, -, -, hloc, -, -⟩ := H
  have h3 := resolvedLocalRingsRegular R hR P hP k E K hK D hD hDi hDK f hf0 hσ
  intro z hz hint
  apply mem_of_forall_isMaximal_fraction Bq z
  intro m hm
  haveI := hm.isPrime
  have hmemO : localizationAt Bq m ∈ principalizedResolutionLocalRings R P k D hD f :=
    hloc _ ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩
  haveI : IsRegularLocalRing (localizationAt Bq m) := h3 _ hmemO
  haveI : IsIntegrallyClosed (localizationAt Bq m) := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hone : (1 : Bq) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hle : Bq ≤ localizationAt Bq m := fun w hw => Algebra.subset_adjoin ⟨⟨w, hw⟩, 1, hone, by simp⟩
  have hintO : _root_.IsIntegral (localizationAt Bq m) z := by
    obtain ⟨p, hpm, hpe⟩ := hint
    let ι : Bq →+* localizationAt Bq m := (Subalgebra.inclusion hle).toRingHom
    refine ⟨p.map ι, hpm.map ι, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpe
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn z hz
  have hzO : z ∈ localizationAt Bq m :=
    (KummerCharts.isIntegrallyClosed_subalgebra_iff (localizationAt Bq m)).1 inferInstance z hintO
      ⟨a, hle ha, b, hle hb, hb0, hab⟩
  have h' : z ∈ ((localizationAt Bq m : Subalgebra k E) : Set E) := hzO
  rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at h'
  exact h'

theorem sharpBasis_coeff_eq_zero_of_sum_eq_zero {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (D : Subalgebra k E) (S : Set E) {n : ℕ}
    (bE : Module.Basis (Fin n) D (LocalGoodness.logDerivationExtensionSubmodule K F D S)) (g : Fin n → E) (hg : ∀ i, g i ∈ InvariantIdeals.fractionFieldIn D)
    (h : ∀ z : E, ∑ i, g i * (bE i : Derivation k E E) z = 0) : ∀ i, g i = 0 := by
  classical
  choose a ha bb hb hb0 he using fun i => InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn (g i) (hg i)
  let s : E := ∏ i, bb i
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb0 i
  have hsg : ∀ i, s * g i ∈ D := by
    intro i
    have : s = bb i * ∏ j ∈ Finset.univ.erase i, bb j :=
      (Finset.mul_prod_erase Finset.univ bb (Finset.mem_univ i)).symm
    rw [he i, this, mul_comm (bb i), mul_assoc, mul_div_cancel₀ _ (hb0 i)]
    exact mul_mem (prod_mem fun j _ => hb j) (ha i)
  let d : Fin n → D := fun i => ⟨s * g i, hsg i⟩
  have hd : ∑ i, d i • bE i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    apply Derivation.ext
    intro z
    rw [derivation_finsetSum_apply, Derivation.zero_apply]
    have e1 : ∀ i, ((d i • bE i : LocalGoodness.logDerivationExtensionSubmodule K F D S) : Derivation k E E) z =
        s * (g i * (bE i : Derivation k E E) z) := fun i => by
      show (s * g i) * (bE i : Derivation k E E) z = _
      ring
    simp only [e1]
    rw [← Finset.mul_sum, h z, mul_zero]
  intro i
  have := Fintype.linearIndependent_iff.1 bE.linearIndependent d hd i
  have h2 : s * g i = 0 := congrArg Subtype.val this
  exact (mul_eq_zero.1 h2).resolve_left hs0

theorem sharpBasis_expand_apply {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (D : Subalgebra k E) (S : Set E) {n : ℕ}
    (bE : Module.Basis (Fin n) D (LocalGoodness.logDerivationExtensionSubmodule K F D S)) (δ : Derivation k E E) (hδ : δ ∈ InvariantIdeals.foliationLogDerivationExtensions K F D S)
    (z : E) : δ z = ∑ i, ((bE.repr ⟨δ, hδ⟩ i : D) : E) * (bE i : Derivation k E E) z := by
  have h := congrArg (fun t : LocalGoodness.logDerivationExtensionSubmodule K F D S => (t : Derivation k E E) z) (bE.sum_repr ⟨δ, hδ⟩)
  simp only [Submodule.coe_sum, derivation_finsetSum_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem sharpBasis_coeff_mem_of_span {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (D : Subalgebra k E) (S : Set E) {n : ℕ}
    (bE : Module.Basis (Fin n) D (LocalGoodness.logDerivationExtensionSubmodule K F D S)) (O : Subalgebra k E) (hDO : D ≤ O)
    (hOF : ∀ z ∈ O, z ∈ InvariantIdeals.fractionFieldIn D) (θ : Derivation k E E) (c : Fin n → E)
    (hcF : ∀ i, c i ∈ InvariantIdeals.fractionFieldIn D) (hθ : ∀ z, θ z = ∑ i, c i * (bE i : Derivation k E E) z)
    {m : ℕ} (e : Fin m → E) (δ : Fin m → Derivation k E E) (he : ∀ j, e j ∈ O)
    (hδ : ∀ j, δ j ∈ InvariantIdeals.foliationLogDerivationExtensions K F D S) (hθ' : ∀ z, θ z = ∑ j, e j * δ j z) : ∀ i, c i ∈ O := by
  classical
  let ρ : Fin m → Fin n → E := fun j i => ((bE.repr ⟨δ j, hδ j⟩ i : D) : E)
  have hg := sharpBasis_coeff_eq_zero_of_sum_eq_zero K F D S bE (fun i => c i - ∑ j, e j * ρ j i)
    (fun i => sub_mem (hcF i) (sum_mem fun j _ => mul_mem (hOF _ (he j))
      (InvariantIdeals.mem_fractionFieldIn_of_mem D (bE.repr ⟨δ j, hδ j⟩ i).2)))
    (fun z => by
      have h2 : θ z = ∑ j, e j * ∑ i, ρ j i * (bE i : Derivation k E E) z := by
        rw [hθ' z]
        exact Finset.sum_congr rfl fun j _ => by rw [sharpBasis_expand_apply K F D S bE (δ j) (hδ j) z]
      simp only [Finset.mul_sum] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [← hθ z, Finset.sum_comm, sub_eq_zero, h2]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  intro i
  have hci : c i = ∑ j, e j * ρ j i := sub_eq_zero.1 (hg i)
  rw [hci]
  exact sum_mem fun j _ => mul_mem (he j) (hDO (bE.repr ⟨δ j, hδ j⟩ i).2)

end Foliation.AllRanks.Global.Assembly
