import Foliation.AllRanks.Local.Assembly.StrongVGAtCentreFromSteps
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Slicing.FirstGrading
import Foliation.AllRanks.Local.TowerCharts.HomogeneousUnitsInBaseField
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Compat.Algebra.SubalgebraSpectrum
import Foliation.Compat.Algebra.DominationAndPullback

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Desingularization.LogRegularModels Compat.Torification

section Res

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def localRingOfPoint (w : SeminormPoint k K) : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨w.R.mul_mem ha.1 hb.1, by
    rw [w.mul a ha.1 b hb.1]; nlinarith [w.nonneg a, w.nonneg b, ha.2, hb.2]⟩
  one_mem' := ⟨w.R.one_mem, w.one.le⟩
  add_mem' := fun {a b} ha hb => ⟨w.R.add_mem ha.1 hb.1, (w.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨w.R.zero_mem, by simpa using w.triv 0⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem v_mul_v_inv_of_isUnitIn {w : SeminormPoint k K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x hx.1 x⁻¹ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

theorem isLocalSubalgebra_localRingOfPoint (w : SeminormPoint k K) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (localRingOfPoint w) := by
  intro x hx
  have hx1 : x ∈ w.R := hx.1
  have h1x : (1 - x) ∈ localRingOfPoint w := (localRingOfPoint w).sub_mem (localRingOfPoint w).one_mem hx
  have key : ∀ y ∈ localRingOfPoint w, w.v y = 1 → IsUnitIn (localRingOfPoint w) y := by
    intro y hy hv
    have hU : IsUnitIn w.R y := by
      by_contra hn
      have := (w.supp y hy.1).2 hn
      rw [hv] at this; exact one_ne_zero this
    have hinv := v_mul_v_inv_of_isUnitIn hU
    rw [hv, one_mul] at hinv
    exact ⟨hy, hU.2.1, hU.2.2, hinv.le⟩
  by_cases hv : w.v x = 1
  · exact Or.inl (key x hx hv)
  · right
    have hlt : w.v x < 1 := lt_of_le_of_ne hx.2 hv
    have hsum := w.add x hx1 (1 - x) h1x.1
    rw [add_sub_cancel, w.one] at hsum
    have : w.v (1 - x) = 1 := by
      rcases le_max_iff.1 hsum with h | h
      · exact absurd h (not_le.2 hlt)
      · exact le_antisymm h1x.2 h
    exact key _ h1x this

theorem localRingOfPoint_dominates_centre {w : SeminormPoint k K} {R : Subalgebra k K} (h : w.HasCenter R) : Dominates (localRingOfPoint w) R := by
  refine ⟨fun f hf => ⟨h.1 hf, (h.2 f hf).1⟩, fun f ⟨hf, hnu⟩ => ⟨⟨h.1 hf, (h.2 f hf).1⟩, fun hu => ?_⟩⟩
  have hlt : w.v f < 1 := (h.2 f hf).2.2 hnu
  have hinv : w.v f * w.v f⁻¹ = 1 := by
    rw [← w.mul f (h.1 hf) f⁻¹ hu.2.2.1, mul_inv_cancel₀ hu.2.1, w.one]
  nlinarith [w.nonneg f, w.nonneg f⁻¹, hu.2.2.2]

theorem centre_unique_of_isVariety {W : Model k K} (hW : IsNormalVariety W) {w : SeminormPoint k K} {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (c1 : w.HasCenter R₁) (c2 : w.HasCenter R₂) : R₁ = R₂ :=
  Compat.Algebra.LogOrder.eq_of_dominates_of_mem_variety (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hW (isLocalSubalgebra_localRingOfPoint w) h1 h2 (localRingOfPoint_dominates_centre c1) (localRingOfPoint_dominates_centre c2)

theorem isLocalSubalgebra_of_centre {w : SeminormPoint k K} {R : Subalgebra k K} (h : w.HasCenter R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  intro x hx
  by_contra hn
  push Not at hn
  have h1 : w.v x < 1 := (h.2 x hx).2.2 hn.1
  have hx' : (1 - x) ∈ R := R.sub_mem R.one_mem hx
  have h2 : w.v (1 - x) < 1 := (h.2 _ hx').2.2 hn.2
  have hsum := w.add x (h.1 hx) (1 - x) (h.1 hx')
  rw [add_sub_cancel, w.one] at hsum
  exact absurd hsum (not_le.2 (max_lt h1 h2))

theorem dominates_of_centre_le {w : SeminormPoint k K} {R R' : Subalgebra k K} (h : w.HasCenter R) (h' : w.HasCenter R') (hle : R ≤ R') :
    Dominates R' R :=
  ⟨hle, fun f ⟨hf, hnu⟩ => ⟨hle hf, fun hu => (((h'.2 f (hle hf)).2).1 ((h.2 f hf).2.2 hnu)) hu⟩⟩

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (T : Set K) :
    spanIn R' (spanIn R T) = spanIn R' T := by
  unfold spanIn
  apply congrArg
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R' T) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun r y _ hy => ?_) hx
    have : r • y = (⟨(r : K), hle r.2⟩ : R') • y := rfl
    rw [this]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

end Res

section RL

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem mem_of_isIntegral_of_integrallyClosed (K : IntermediateField k E) (S : Subalgebra k E) (hle : S ≤ K.toSubalgebra)
    [IsIntegrallyClosed S] [IsDomain S] (hfrac : ∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) {z : E} (hzK : z ∈ K)
    (hz : IsIntegral S z) : z ∈ S := by
  letI algSK : Algebra S K := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : FaithfulSMul S K :=
    (faithfulSMul_iff_algebraMap_injective S K).2 (Subalgebra.inclusion_injective hle)
  haveI : IsFractionRing S K := by
    refine IsFractionRing.of_field S K fun x => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hfrac x x.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  let jK : K →ₐ[S] E := { (IntermediateField.val K).toRingHom with commutes' := fun _ => rfl }
  have hz' : IsIntegral S (⟨z, hzK⟩ : K) := (isIntegral_algHom_iff jK (fun a b h => Subtype.ext h)).1 hz
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S) (K := K)).1 hz'
  have : (y : E) = z := congrArg (fun t : K => (t : E)) hy
  rw [← this]; exact y.2

theorem mem_of_forall_maximal_localizationAt (S : Subalgebra k E) {z : E}
    (h : ∀ M : Ideal S, M.IsMaximal → z ∈ Statement.RationalCharts.localizationAt S M) : z ∈ S := by
  let I : Ideal S :=
    { carrier := {b | (b : E) * z ∈ S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : S) : E) * z ∈ S
        rw [Subalgebra.coe_add, add_mul]; exact S.add_mem ha hb
      zero_mem' := by show ((0 : S) : E) * z ∈ S; rw [Subalgebra.coe_zero, zero_mul]; exact S.zero_mem
      smul_mem' := fun c {b} hb => by
        show ((c * b : S) : E) * z ∈ S
        rw [Subalgebra.coe_mul, mul_assoc]; exact S.mul_mem c.2 hb }
  by_cases h1 : (1 : S) ∈ I
  · have : ((1 : S) : E) * z ∈ S := h1
    rwa [Subalgebra.coe_one, one_mul] at this
  · exfalso
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (fun ht => h1 (ht ▸ Submodule.mem_top))
    obtain ⟨a, b, hb, he⟩ := (Slicing.mem_localizationAt_iff S M hM.isPrime z).1 (h M hM)
    have hb0 : (b : E) ≠ 0 := fun h0 => hb (by
      have : b = 0 := Subtype.ext h0
      rw [this]; exact M.zero_mem)
    apply hb; apply hIM
    show (b : E) * z ∈ S
    rw [he, mul_div_cancel₀ _ hb0]; exact a.2

variable {n ρ : ℕ} {D : UniformizationData k Ω E}

theorem coe_ne_zero_of_not_mem_supportPrime (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : a ∉ D.supportPrime) : (a : E) ≠ 0 := fun h0 => ha (by
  have : a = 0 := Subtype.ext h0
  rw [this]; exact D.supportPrime.zero_mem)

theorem rho_ne_zero_of_not_mem_supportPrime (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : a ∉ D.supportPrime) : D.ρ a ≠ 0 := fun h0 =>
  ha (hV.ker_ρ ▸ (RingHom.mem_ker.2 h0))

theorem not_mem_supportPrime_of_rho_ne_zero (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : D.ρ a ≠ 0) : a ∉ D.supportPrime := fun h =>
  ha (RingHom.mem_ker.1 (hV.ker_ρ.symm ▸ h))

theorem exists_norm_rho_lt_one (hV : D.IsValidWithoutGoodOrDensity n ρ) : ∃ g : D.A, g ∉ D.supportPrime ∧ ‖D.ρ g‖ < 1 := by
  obtain ⟨a, haK, ha0, ha1⟩ := hV.exists_norm_ne_one
  have hsub : Algebra.adjoin k (Set.range D.ρ) ≤ D.ρ.range :=
    Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 haK
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range D.ρ).1 (hsub hr)
  obtain ⟨y, rfl⟩ := (AlgHom.mem_range D.ρ).1 (hsub hs)
  have hy : D.ρ y ≠ 0 := fun h => ha0 (by rw [h, div_zero])
  have hx : D.ρ x ≠ 0 := fun h => ha0 (by rw [h, zero_div])
  by_cases h1 : ‖D.ρ x‖ < 1
  · exact ⟨x, not_mem_supportPrime_of_rho_ne_zero hV hx, h1⟩
  by_cases h2 : ‖D.ρ y‖ < 1
  · exact ⟨y, not_mem_supportPrime_of_rho_ne_zero hV hy, h2⟩
  exfalso; apply ha1
  have e1 : ‖D.ρ x‖ = 1 := le_antisymm (hV.norm_le_one x) (not_lt.1 h1)
  have e2 : ‖D.ρ y‖ = 1 := le_antisymm (hV.norm_le_one y) (not_lt.1 h2)
  rw [norm_div, e1, e2, div_one]

theorem w_mem_divisibleValueGroup_of_not_mem_supportPrime (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : a ∉ D.supportPrime) : D.residueValue a ∈ divisibleValueGroup D.residueField :=
  Submodule.subset_span ⟨D.ρ a, ⟨IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩, rho_ne_zero_of_not_mem_supportPrime hV ha⟩, rfl⟩

theorem w_pos_of_norm_rho_lt_one (hV : D.IsValidWithoutGoodOrDensity n ρ) {a : D.A} (ha : a ∉ D.supportPrime) (h1 : ‖D.ρ a‖ < 1) : 0 < D.residueValue a := by
  have h0 : 0 < ‖D.ρ a‖ := norm_pos_iff.2 (rho_ne_zero_of_not_mem_supportPrime hV ha)
  show 0 < -Real.log ‖D.ρ a‖
  have := Real.log_neg h0 h1
  linarith

theorem exists_mul_root_isIntegral (hV : D.IsValidWithoutGoodOrDensity n ρ) (i : Fin D.numBoundary) : ∃ s : D.A, s ∉ D.supportPrime ∧ IsIntegral D.A ((s : E) * D.n i) := by
  obtain ⟨hm, hG, hn, -⟩ := hV.isWeakKummerData
  obtain ⟨a, b, hb, he⟩ := (Slicing.mem_localizationAt_iff D.A D.supportPrime hV.supportPrime_isPrime (D.G i)).1 (hG i)
  have hb0 := coe_ne_zero_of_not_mem_supportPrime hV hb
  refine ⟨b, hb, ⟨Polynomial.X ^ D.rootOrder - Polynomial.C (b ^ (D.rootOrder - 1) * a), Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, mul_pow, hn i, he, map_mul, map_pow]
  show (b : E) ^ D.rootOrder * ((a : E) / b) - (b : E) ^ (D.rootOrder - 1) * a = 0
  have : (b : E) ^ D.rootOrder = (b : E) ^ (D.rootOrder - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [this]; field_simp; ring

end RL

end Foliation.AllRanks.Local.Assembly
