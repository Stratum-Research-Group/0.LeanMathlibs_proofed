import Foliation.Curves.Local.Derivations.BoundedDerivationBasic

open scoped Topology
universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] (L : IntermediateField k Ω)

theorem intermediateField_coe_ne_zero {a : L} (ha : a ≠ 0) : (a : Ω) ≠ 0 := fun h => ha (Subtype.ext h)

theorem norm_le_exp_mul_of_le_derivationOrderOn (θ0 : L → Ω) (hθ0 : θ0 0 = 0) {m : ℝ}
    (hm : (m : EReal) ≤ derivationOrderOn L θ0) (a : L) : ‖θ0 a‖ ≤ Real.exp (-m) * ‖(a : Ω)‖ := by
  by_cases ha : a = 0
  · subst ha; rw [hθ0]; simp
  have ha' := intermediateField_coe_ne_zero L ha
  have := (le_derivationOrderOn_iff' L θ0 (m : EReal)).1 hm a ha
  refine norm_le_exp_mul_of_le_addVal_sub m ha' ?_
  rw [nu_of_ne ha'] at this ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2 this

theorem exists_norm_le_of_bot_lt_derivationOrderOn (θ0 : Derivation k L Ω) (hb : ⊥ < derivationOrderOn L (fun a => θ0 a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : L, ‖θ0 a‖ ≤ C * ‖(a : Ω)‖ := by
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  exact ⟨Real.exp (-m), Real.exp_pos _,
    norm_le_exp_mul_of_le_derivationOrderOn L (fun a => θ0 a) (map_zero θ0) hm.le⟩

theorem boundedDerivation_eq_of_eqOn_dense (hL : Dense (L : Set Ω)) {θ θ' : Derivation k Ω Ω} (hθ : IsBoundedDerivation θ)
    (hθ' : IsBoundedDerivation θ') (h : ∀ a : L, θ a = θ' a) : θ = θ' := by
  have := Continuous.ext_on hL (continuous_of_isBoundedDerivation hθ) (continuous_of_isBoundedDerivation hθ') (fun x hx => h ⟨x, hx⟩)
  exact Derivation.ext (congrFun this)

theorem derivationOrder_eq_derivationOrderOn_of_dense (hL : Dense (L : Set Ω)) {θ : Derivation k Ω Ω} (hθ : IsBoundedDerivation θ) :
    derivationOrder θ = derivationOrderOn L (fun a => θ a) := by
  refine le_antisymm (le_iInf₂ fun a ha => phi_le_nu_apply_sub_nu θ (intermediateField_coe_ne_zero L ha)) ?_
  refine ereal_le_of_forall_real_le_imp_le fun m hm => ?_
  have hb := norm_le_exp_mul_of_le_derivationOrderOn L (fun a => θ a) (map_zero θ) hm
  have hall : ∀ x, ‖θ x‖ ≤ Real.exp (-m) * ‖x‖ := fun x =>
    hL.denseRange_val.induction_on x
      (isClosed_le (continuous_norm.comp (continuous_of_isBoundedDerivation hθ)) (continuous_const.mul continuous_norm))
      hb
  have := neg_log_le_derivationOrder_of_norm_le (Real.exp_pos _) hall
  rwa [Real.log_exp, neg_neg] at this

theorem exists_boundedExtension_of_dense [CompleteSpace Ω] (hL : Dense (L : Set Ω)) (θ0 : Derivation k L Ω)
    (hb : ⊥ < derivationOrderOn L (fun a => θ0 a)) :
    ∃ θ : Derivation k Ω Ω, IsBoundedDerivation θ ∧ ∀ a : L, θ a = θ0 a := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_le_of_bot_lt_derivationOrderOn L θ0 hb
  let e : L → Ω := Subtype.val
  have hiso : Isometry e :=
    AddMonoidHomClass.isometry_of_norm (L.val : L →ₐ[k] Ω) (fun _ => rfl)
  have he : IsUniformInducing e := hiso.isUniformInducing
  have hd : DenseRange e := hL.denseRange_val
  let f : L → Ω := fun a => θ0 a
  have hfu : UniformContinuous f :=
    AddMonoidHomClass.uniformContinuous_of_bound (θ0.toLinearMap.toAddMonoidHom) C (fun a => hbd a)
  let g := (he.isDenseInducing hd).extend f
  have hg_e : ∀ a : L, g (a : Ω) = θ0 a := uniformly_extend_of_ind he hd hfu
  have hgc : Continuous g := (uniformContinuous_uniformly_extend he hd hfu).continuous
  have hadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => g (x + y) = g x + g y) ?_ ?_ x y
    · exact isClosed_eq (hgc.comp continuous_add)
        ((hgc.comp continuous_fst).add (hgc.comp continuous_snd))
    · intro a b
      show g ((a : Ω) + (b : Ω)) = g a + g b
      rw [← IntermediateField.coe_add, hg_e, hg_e, hg_e, map_add]
  have hsmul' : ∀ (c : k) x, g (algebraMap k Ω c * x) = algebraMap k Ω c * g x := by
    intro c x
    refine hd.induction_on (p := fun x => g (algebraMap k Ω c * x) = algebraMap k Ω c * g x) x ?_ ?_
    · exact isClosed_eq (hgc.comp (continuous_const.mul continuous_id))
        (continuous_const.mul hgc)
    · intro a
      show g (algebraMap k Ω c * (a : Ω)) = algebraMap k Ω c * g a
      have h1 : algebraMap k Ω c * (a : Ω) = ((c • a : L) : Ω) := by
        rw [← Algebra.smul_def]; rfl
      rw [h1, hg_e, hg_e, θ0.map_smul, Algebra.smul_def]
  have hsmul : ∀ (c : k) x, g (c • x) = c • g x := by
    intro c x; rw [Algebra.smul_def, Algebra.smul_def]; exact hsmul' c x
  have hleib : ∀ x y, g (x * y) = x * g y + y * g x := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => g (x * y) = x * g y + y * g x) ?_ ?_ x y
    · exact isClosed_eq (hgc.comp continuous_mul)
        ((continuous_fst.mul (hgc.comp continuous_snd)).add
          (continuous_snd.mul (hgc.comp continuous_fst)))
    · intro a b
      show g ((a : Ω) * (b : Ω)) = (a : Ω) * g b + (b : Ω) * g a
      rw [← IntermediateField.coe_mul, hg_e, hg_e, hg_e, Derivation.leibniz, Algebra.smul_def,
        Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
  let D : Ω →ₗ[k] Ω := { toFun := g, map_add' := hadd, map_smul' := hsmul }
  let θ : Derivation k Ω Ω := Derivation.mk' D (fun a b => by
    show g (a * b) = a • g b + b • g a
    rw [smul_eq_mul, smul_eq_mul]; exact hleib a b)
  have hbnd : ∀ x, ‖θ x‖ ≤ C * ‖x‖ := fun x =>
    hd.induction_on (p := fun x => ‖g x‖ ≤ C * ‖x‖) x
      (isClosed_le (continuous_norm.comp hgc) (continuous_const.mul continuous_norm))
      (fun a => by show ‖g (a : Ω)‖ ≤ C * ‖(a : Ω)‖; rw [hg_e]; exact hbd a)
  exact ⟨θ, lt_of_lt_of_le (EReal.bot_lt_coe _) (neg_log_le_derivationOrder_of_norm_le hC hbnd), fun a => hg_e a⟩

theorem existsUnique_boundedExtension_of_dense [IsUltrametricDist Ω] [CompleteSpace Ω] (hL : Dense (L : Set Ω))
    (hbdd : ∀ θ0 : Derivation k L Ω, ⊥ < derivationOrderOn L (fun a => θ0 a)) :
    (∀ θ0 : Derivation k L Ω, ∃! θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : L, θ a = θ0 a) ∧
    ∀ θ ∈ boundedDerivations k Ω, derivationOrder θ = derivationOrderOn L (fun a => θ a) := by
  refine ⟨fun θ0 => ?_, fun θ hθ => derivationOrder_eq_derivationOrderOn_of_dense L hL ((mem_boundedDerivations_iff θ).1 hθ)⟩
  obtain ⟨θ, hθb, hθ⟩ := exists_boundedExtension_of_dense L hL θ0 (hbdd θ0)
  refine ⟨θ, ⟨(mem_boundedDerivations_iff θ).2 hθb, hθ⟩, fun θ' ⟨hθ'D, hθ'⟩ => ?_⟩
  exact boundedDerivation_eq_of_eqOn_dense L hL ((mem_boundedDerivations_iff θ').1 hθ'D) hθb (fun a => by rw [hθ', hθ])

end Foliation.Curves.Local.Derivations
