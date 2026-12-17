import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleStatements
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

theorem charZero_of_std (h : IsStandardFramedSetup K F) : CharZero Ω := by
  have := h.1.1
  exact charZero_of_injective_algebraMap (algebraMap k Ω).injective

theorem norm_apply_le_of_nu_bound (θ : Ω → Ω) (h0 : θ 0 = 0) (c : ℝ)
    (h : ∀ x : Ω, x ≠ 0 → (c : EReal) + addVal x ≤ addVal (θ x)) (x : Ω) :
    ‖θ x‖ ≤ Real.exp (-c) * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp [h0]
  have h1 := h x hx
  rw [nu_eq_neg_log_norm hx, ← EReal.coe_add, coe_le_nu_iff'] at h1
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc ‖θ x‖ ≤ Real.exp (-(c + addValReal x)) := h1
    _ = Real.exp (-c) * ‖x‖ := by
      unfold addValReal
      rw [show -(c + -Real.log ‖x‖) = -c + Real.log ‖x‖ by ring, Real.exp_add, Real.exp_log hpos]

theorem lipschitz_of_bdd_derivation (θ : Derivation k Ω Ω) (hθ : IsBoundedDerivation θ) : ∃ L : ℝ, 0 < L ∧ ∀ x, ‖θ x‖ ≤ L * ‖x‖ := by
  obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hθ
  refine ⟨Real.exp (-c), Real.exp_pos _, norm_apply_le_of_nu_bound θ (map_zero θ) c (fun x hx => ?_)⟩
  have h2 : derivationOrder θ ≤ addVal (θ x) - addVal x := by unfold derivationOrder; exact iInf_le_of_le x (iInf_le _ hx)
  have h1 : (c : EReal) ≤ addVal (θ x) - addVal x := le_trans hc.le h2
  rw [nu_eq_neg_log_norm hx] at h1 ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp h1

variable (S : DenseBlockData F)

theorem towerTopField_le_Ka_of_isStandard (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.towerTopField ≤ algClosureInCompletion K :=
  ((hB.2.2.2.1 S.tower hstd.tower_maxThick.1 S.tower.numBlocks S.tower.numBlocks le_rfl).2)

theorem Df_coe_Ka (a : algClosureInCompletion K) : S.derivationFn a = ((S.derivation a : algClosureInCompletion K) : Ω) := by
  unfold DenseBlockData.derivationFn derivationToFun; rw [dif_pos a.2]

def dOnLJ (hle : S.towerTopField ≤ algClosureInCompletion K) : Derivation k S.towerTopField Ω :=
  Derivation.mk'
    { toFun := fun a => ((S.derivation ⟨a, hle a.2⟩ : algClosureInCompletion K) : Ω)
      map_add' := fun a b => by
        have : (⟨((a + b : S.towerTopField) : Ω), hle (a + b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ + ⟨b, hle b.2⟩ := rfl
        rw [this, map_add]; rfl
      map_smul' := fun c a => by
        have : (⟨((c • a : S.towerTopField) : Ω), hle (c • a).2⟩ : algClosureInCompletion K) = c • ⟨a, hle a.2⟩ := rfl
        rw [this, (S.derivation).map_smul]; rfl }
    (fun a b => by
      have : (⟨((a * b : S.towerTopField) : Ω), hle (a * b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ * ⟨b, hle b.2⟩ := rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, Derivation.leibniz]
      simp [Algebra.smul_def, smul_eq_mul])

theorem dOnLJ_apply (hle : S.towerTopField ≤ algClosureInCompletion K) (a : S.towerTopField) : dOnLJ S hle a = S.derivationFn a := by
  rw [Df_coe_Ka S ⟨a, hle a.2⟩]; rfl

theorem extendedDerivation_mem_boundedDerivations_and_eq_Df (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    S.extendedDerivation ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedDerivation a = S.derivationFn a := by
  have hle := towerTopField_le_Ka_of_isStandard S hstd hB
  obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.tower_maxThick).1 (dOnLJ S hle)
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a :=
    ⟨θ, hθ.1, fun a => by rw [hθ.2 a, dOnLJ_apply S hle]⟩
  unfold DenseBlockData.extendedDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem bdd_of_mem_boundedDerivations (hC15 : MaxThickTowerDerivationStructure K F) {θ : Derivation k Ω Ω} (hθ : θ ∈ boundedDerivations k Ω) : IsBoundedDerivation θ :=
  (hC15.2.2.2.2.2.1 θ).mp hθ

theorem D_lipschitz_on_Ka (hD : S.IsDerivationBounded) : ∃ L : ℝ, 0 < L ∧ ∀ a : algClosureInCompletion K, ‖((S.derivation a : algClosureInCompletion K) : Ω)‖ ≤ L * ‖(a : Ω)‖ := by
  obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hD
  refine ⟨Real.exp (-c), Real.exp_pos _, fun a => ?_⟩
  have key := norm_apply_le_of_nu_bound (fun x : Ω => S.derivationFn x) (by simpa [Df_coe_Ka] using Df_coe_Ka S 0) c
    (fun x hx => by
      by_cases hxa : x ∈ algClosureInCompletion K
      · have h1 := (le_derivationOrderOn_iff' (algClosureInCompletion K) (fun a => ((S.derivation a : algClosureInCompletion K) : Ω)) c).mp hc.le ⟨x, hxa⟩
          (fun h => hx (congrArg Subtype.val h))
        simpa [Df_coe_Ka S ⟨x, hxa⟩] using h1
      · have : S.derivationFn x = 0 := by unfold DenseBlockData.derivationFn derivationToFun; rw [dif_neg hxa]
        rw [this, nu_zero']; exact le_top) (a : Ω)
  simpa [Df_coe_Ka] using key

theorem isAlgebraic_of_le_intermediateField {E E' : IntermediateField k Ω} (h : E ≤ E') {x : Ω}
    (hx : IsAlgebraic E x) : IsAlgebraic E' x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).toRingHom.injective).mpr hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap E' Ω).comp (IntermediateField.inclusion h).toRingHom = algebraMap E Ω :=
      RingHom.ext fun _ => rfl
    rw [hc]; simpa [Polynomial.aeval_def] using hpx

theorem isAlgebraic_Ka (a : algClosureInCompletion K) : IsAlgebraic K (a : Ω) :=
  mem_algebraicClosure_iff.mp a.2

theorem intermediateField_le_Ka : K ≤ algClosureInCompletion K := fun x hx =>
  mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap (R := K) (A := Ω) ⟨x, hx⟩)

def constantsKa (δ : Derivation k (algClosureInCompletion K) Ω) : IntermediateField k Ω where
  carrier := {x | ∃ h : x ∈ algClosureInCompletion K, δ ⟨x, h⟩ = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, δ.leibniz, ha', hb', smul_zero, smul_zero, add_zero]
  one_mem' := ⟨one_mem _, by
    have : (⟨1, one_mem _⟩ : algClosureInCompletion K) = 1 := rfl
    rw [this]; exact δ.map_one_eq_zero⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, ha', hb', add_zero]
  zero_mem' := ⟨zero_mem _, by
    have : (⟨0, zero_mem _⟩ : algClosureInCompletion K) = 0 := rfl
    rw [this, map_zero]⟩
  algebraMap_mem' := fun c => ⟨(algClosureInCompletion K).algebraMap_mem c, by
    have : (⟨algebraMap k Ω c, (algClosureInCompletion K).algebraMap_mem c⟩ : algClosureInCompletion K) = algebraMap k (algClosureInCompletion K) c := rfl
    rw [this]; exact δ.map_algebraMap c⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    by_cases h0 : a = 0
    · subst h0
      have : (⟨(0 : Ω)⁻¹, inv_mem ha⟩ : algClosureInCompletion K) = 0 := by ext; simp
      rw [this, map_zero]
    · have hne : (⟨a, ha⟩ : algClosureInCompletion K) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      have : (⟨a⁻¹, inv_mem ha⟩ : algClosureInCompletion K) = (⟨a, ha⟩ : algClosureInCompletion K)⁻¹ := rfl
      rw [this]
      have h1 := δ.leibniz (⟨a, ha⟩ : algClosureInCompletion K) (⟨a, ha⟩ : algClosureInCompletion K)⁻¹
      rw [mul_inv_cancel₀ hne, δ.map_one_eq_zero, ha', smul_zero, add_zero] at h1
      have h2 := h1.symm
      rw [Algebra.smul_def, mul_eq_zero] at h2
      rcases h2 with h | h
      · exact absurd ((map_eq_zero_iff _ (algebraMap (algClosureInCompletion K) Ω).injective).mp h) hne
      · exact h

theorem mem_constantsKa (δ : Derivation k (algClosureInCompletion K) Ω) {a : algClosureInCompletion K} (h : δ a = 0) : (a : Ω) ∈ constantsKa δ :=
  ⟨a.2, h⟩

theorem eq_zero_of_isAlgebraic_constantsKa (hstd : IsStandardFramedSetup K F) (δ : Derivation k (algClosureInCompletion K) Ω) (a : algClosureInCompletion K)
    (ha : IsAlgebraic (constantsKa δ) (a : Ω)) : δ a = 0 := by
  have := charZero_of_std hstd
  set E := constantsKa δ
  have hle : E ≤ algClosureInCompletion K := fun x hx => hx.1
  letI : Algebra E (algClosureInCompletion K) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have hcoe : ∀ p : Polynomial E, ((Polynomial.aeval a p : algClosureInCompletion K) : Ω) = Polynomial.aeval (a : Ω) p := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ p (algebraMap E (algClosureInCompletion K)) (algClosureInCompletion K).val.toRingHom a
    have hc : (algClosureInCompletion K).val.toRingHom.comp (algebraMap E (algClosureInCompletion K)) = algebraMap E Ω := RingHom.ext fun _ => rfl
    rw [hc] at this; exact this
  have hkill : ∀ c : E, δ (algebraMap E (algClosureInCompletion K) c) = 0 := fun c => by
    obtain ⟨h1, h2⟩ := c.2
    exact h2
  have hsep : (minpoly E (a : Ω)).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
  have h0 := ThickTowers.derivation_aeval_eq_derivative_smul_of_kills_field δ hkill a (minpoly E (a : Ω))
  have hz : (Polynomial.aeval a (minpoly E (a : Ω)) : algClosureInCompletion K) = 0 := by
    apply Subtype.val_injective
    rw [hcoe, minpoly.aeval]; rfl
  rw [hz, map_zero] at h0
  have hd : ((Polynomial.aeval a (Polynomial.derivative (minpoly E (a : Ω))) : algClosureInCompletion K) : Ω) ≠ 0 := by
    rw [hcoe]; exact hsep.aeval_derivative_ne_zero (minpoly.aeval E (a : Ω))
  rw [Algebra.smul_def] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left hd

theorem D_comm_decompositionGroup (hstd : S.IsStandard) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hσ : σ ∈ decompositionGroup K) (a : algClosureInCompletion K) :
    S.derivation (σ a) = σ (S.derivation a) := by
  obtain ⟨D', hD'⟩ := ThickTowers.exists_derivation_transport_algEquiv σ S.derivation
  set δ : Derivation k (algClosureInCompletion K) Ω := (Algebra.linearMap (algClosureInCompletion K) Ω).compDer (D' - S.derivation) with hδ
  have hK : ∀ b : algClosureInCompletion K, (b : Ω) ∈ K → δ b = 0 := by
    intro b hb
    have h1 : σ b = b := hσ.1 b hb
    have h2 : σ (S.derivation b) = S.derivation b := hσ.1 _ (hstd.derivation_mem_field b hb)
    have h3 : D' b = S.derivation b := by rw [← h1, hD' b, h1, h2]
    simp [hδ, h3]
  have hall : ∀ b : algClosureInCompletion K, δ b = 0 := fun b =>
    eq_zero_of_isAlgebraic_constantsKa hstd.standard δ b (isAlgebraic_of_le_intermediateField (fun x hx => mem_constantsKa δ (hK ⟨x, intermediateField_le_Ka hx⟩ hx))
      (isAlgebraic_Ka b))
  have h4 : D' (σ a) = S.derivation (σ a) := by
    have h5 := hall (σ a)
    change ((((D' - S.derivation) (σ a)) : algClosureInCompletion K) : Ω) = 0 at h5
    have h6 : (D' - S.derivation) (σ a) = 0 := Subtype.val_injective h5
    rw [Derivation.sub_apply, sub_eq_zero] at h6
    exact h6
  rw [← h4, hD']

theorem extendedDerivation_lipschitz (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ‖S.extendedDerivation x‖ ≤ L * ‖x‖ :=
  lipschitz_of_bdd_derivation _ (bdd_of_mem_boundedDerivations hC15 (extendedDerivation_mem_boundedDerivations_and_eq_Df S hstd hC15 hB).1)

theorem extendsDerivation_of_isDerivationBounded (hstd : S.IsStandard) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hD : S.IsDerivationBounded) :
    ExtendsDerivation S.derivation S.extendedDerivation := by
  obtain ⟨hDD, hDhat⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df S hstd hC15 hB
  obtain ⟨L1, hL1, hl1⟩ := extendedDerivation_lipschitz S hstd hC15 hB
  obtain ⟨L2, hL2, hl2⟩ := D_lipschitz_on_Ka S hD
  have hle := towerTopField_le_Ka_of_isStandard S hstd hB
  have hdense : Dense (S.towerTopField : Set Ω) := hC15.2.1 S.tower hstd.tower_maxThick
  intro a
  change S.extendedDerivation (a : Ω) = ((S.derivation a : algClosureInCompletion K) : Ω)
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨b, hb, hab⟩ := hdense.exists_dist_lt (a : Ω) (show 0 < ε / (L1 + L2) by positivity)
  rw [dist_eq_norm] at hab
  set b' : algClosureInCompletion K := ⟨b, hle hb⟩
  have hDb : S.extendedDerivation b = ((S.derivation b' : algClosureInCompletion K) : Ω) := by rw [hDhat ⟨b, hb⟩, Df_coe_Ka S b']
  have hsplit : S.extendedDerivation (a : Ω) - ((S.derivation a : algClosureInCompletion K) : Ω) =
      S.extendedDerivation ((a : Ω) - b) + ((S.derivation (b' - a) : algClosureInCompletion K) : Ω) := by
    rw [map_sub, hDb, map_sub]; push_cast; ring
  have h1 : ‖S.extendedDerivation ((a : Ω) - b)‖ ≤ L1 * ‖(a : Ω) - b‖ := hl1 _
  have h2 : ‖((S.derivation (b' - a) : algClosureInCompletion K) : Ω)‖ ≤ L2 * ‖(a : Ω) - b‖ := by
    have := hl2 (b' - a)
    rwa [show (((b' - a : algClosureInCompletion K)) : Ω) = -((a : Ω) - b) by push_cast; ring, norm_neg] at this
  rw [hsplit]
  calc ‖S.extendedDerivation ((a : Ω) - b) + ((S.derivation (b' - a) : algClosureInCompletion K) : Ω)‖
      ≤ L1 * ‖(a : Ω) - b‖ + L2 * ‖(a : Ω) - b‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (L1 + L2) * ‖(a : Ω) - b‖ := by ring
    _ ≤ (L1 + L2) * (ε / (L1 + L2)) := by gcongr
    _ = 0 + ε := by field_simp; ring

end

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem extendedDerivation_extends_and_preserves_completionIn_and_comm_decompositionGroup (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) : S.DhatExtendsCommutesGalois := by
  intro hstd hD
  have hext := extendsDerivation_of_isDerivationBounded S hstd hC15 hB hD
  obtain ⟨L1, hL1, hl1⟩ := extendedDerivation_lipschitz S hstd hC15 hB
  have hcont : Continuous S.extendedDerivation :=
    AddMonoidHomClass.continuous_of_bound S.extendedDerivation L1 hl1
  refine ⟨hext, ?_, ?_⟩
  · intro h hh
    refine map_mem_closure hcont hh (fun a ha => ?_)
    have e1 := hext ⟨a, intermediateField_le_Ka ha⟩
    change S.extendedDerivation a = ((S.derivation ⟨a, intermediateField_le_Ka ha⟩ : algClosureInCompletion K) : Ω) at e1
    rw [e1]
    exact hstd.derivation_mem_field _ ha
  · intro σ hσ h h' hg ε hε
    obtain ⟨a, ha1, ha2⟩ := hg (ε / (L1 + 1)) (by positivity)
    refine ⟨S.derivation a, ?_, ?_⟩
    · have e1 : S.extendedDerivation (a : Ω) = ((S.derivation a : algClosureInCompletion K) : Ω) := hext a
      rw [← e1, ← map_sub]
      calc ‖S.extendedDerivation (h - a)‖ ≤ L1 * ‖h - a‖ := hl1 _
        _ ≤ L1 * (ε / (L1 + 1)) := by gcongr
        _ < ε := by rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith
    · have e1 : S.extendedDerivation ((σ a : algClosureInCompletion K) : Ω) = ((S.derivation (σ a) : algClosureInCompletion K) : Ω) := hext (σ a)
      rw [← D_comm_decompositionGroup S hstd σ hσ a, ← e1, ← map_sub]
      calc ‖S.extendedDerivation (h' - (σ a : algClosureInCompletion K))‖ ≤ L1 * ‖h' - (σ a : algClosureInCompletion K)‖ := hl1 _
        _ ≤ L1 * (ε / (L1 + 1)) := by gcongr
        _ < ε := by rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
