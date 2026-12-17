import Foliation.AllRanks.Local.Slicing.TransportDeterminedByImage

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Gen

variable {k EH : Type u} [Field k] [Field EH] [Algebra k EH]

noncomputable def derivationRestrictSubfield (η : Derivation k EH EH) (K : IntermediateField k EH) (h : ∀ x ∈ K, η x ∈ K) :
    Derivation k K K :=
  Derivation.mk'
    { toFun := fun x => ⟨η x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp only [IntermediateField.coe_add, map_add])
      map_smul' := fun c x => Subtype.ext (by
        simp only [IntermediateField.coe_smul, RingHom.id_apply]; exact Derivation.map_smul η c (x : EH)) }
    (fun a b => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, IntermediateField.coe_mul, IntermediateField.coe_add,
        smul_eq_mul, Derivation.leibniz]))

theorem derivationRestrictSubfield_apply (η : Derivation k EH EH) (K : IntermediateField k EH) (h : ∀ x ∈ K, η x ∈ K) (x : K) :
    ((derivationRestrictSubfield η K h x : K) : EH) = η x := rfl

theorem conjDerivation_mem_extendedFoliation {K : IntermediateField k EH} {F : Submodule K (Derivation k K K)} (g : EH ≃ₐ[K] EH)
    (η : Derivation k EH EH) (hη : η ∈ extendedFoliation K F) : conjDerivation g η ∈ extendedFoliation K F := by
  have hg : ∀ x ∈ K, g x = x := fun x hx => g.commutes ⟨x, hx⟩
  have hgs : ∀ x ∈ K, g.symm x = x := fun x hx => g.symm.commutes ⟨x, hx⟩
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Dd, hD, hxD⟩ := hx
    refine Submodule.subset_span ⟨Dd, hD, fun a => ?_⟩
    rw [conjDerivation_apply, hgs _ a.2, hxD a, hg _ (Dd a).2]
  | zero =>
    have e : conjDerivation g (0 : Derivation k EH EH) = 0 := by
      ext w; simp [conjDerivation_apply]
    rw [e]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : conjDerivation g (x + y) = conjDerivation g x + conjDerivation g y := by
      ext w; simp [conjDerivation_apply]
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : conjDerivation g (a • x) = g a • conjDerivation g x := by
      ext w; simp [conjDerivation_apply]
    rw [e]; exact Submodule.smul_mem _ _ hx

end Gen

section KH

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem derivation_ext_of_sliceLocalRing (hSl : P.IsSliceMap jH) (δ1 δ2 : Derivation k EH EH) (h : ∀ w ∈ P.sliceBaseRing jH, δ1 w = δ2 w) :
    δ1 = δ2 := by
  have hK : ∀ x ∈ P.sliceField jH, δ1 x = δ2 x := by
    intro x hx
    obtain ⟨r, hr, s, hs, hs0, hxs⟩ := exists_den_of_mem_sliceField P jH hx
    have e1 := congrArg δ1 hxs
    have e2 := congrArg δ2 hxs
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h r hr, h s hs] at e1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e2
    have : s * δ1 x = s * δ2 x := by linear_combination e1 - e2
    exact mul_left_cancel₀ hs0 this
  ext z
  have hRC : CharZero EH := charZero_of_injective_algebraMap (algebraMap k EH).injective
  have hint : IsIntegral (P.sliceField jH) z := (hSl.2.2.isAlgebraic z).isIntegral
  refine twistedDerivation_eq_of_isAlgebraic (φ := RingHom.id EH) Function.injective_id (isTwistedDerivation_of_derivation δ1) (isTwistedDerivation_of_derivation δ2) z
    ((minpoly (P.sliceField jH) z).map (algebraMap (P.sliceField jH) EH)) ?_ ?_ ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap (P.sliceField jH) EH).injective).mpr (minpoly.ne_zero hint)
  · rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval _ _
  · intro i; rw [Polynomial.coeff_map]; exact hK _ ((minpoly (P.sliceField jH) z).coeff i).2

theorem sliceMapExtendByZero_add_of_mem {x y : E} (hx : x ∈ P.chart.R) (hy : y ∈ P.chart.R) : P.sliceMapExtendByZero jH (x + y) = P.sliceMapExtendByZero jH x + P.sliceMapExtendByZero jH y := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH (add_mem hx hy), sliceMapExtendByZero_apply_of_mem_R P jH hx, sliceMapExtendByZero_apply_of_mem_R P jH hy, ← map_add]
  rfl

theorem sliceMapExtendByZero_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ P.chart.R) :
    P.sliceMapExtendByZero jH (∑ i ∈ s, f i) = ∑ i ∈ s, P.sliceMapExtendByZero jH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, sliceMapExtendByZero_apply_of_mem_R P jH (zero_mem _)]
    exact map_zero jH
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sliceMapExtendByZero_add_of_mem P jH (hf a (Finset.mem_insert_self a s)) (sum_mem (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

end KH

section Q

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

set_option maxHeartbeats 4000000 in

theorem exists_restrictedDerivation_mem_extendedFoliation {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (h6 : SliceProperties k Ω) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations) :
    ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θs δ ∧ δ ∈ extendedFoliation (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) := by
  obtain ⟨hP, hSl, -, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  have hGG : IsFreeStronglyGoodAtCentreLocalization P.chart := hQ.2.1
  obtain ⟨-, h6'⟩ := h6 n ρ E D P hP hGG
  obtain ⟨h1all, h2all, h4all, -⟩ := h6' Q.sliceAmbient Q.sliceMap hSl
  obtain ⟨-, -, -, -, -, -, -, hzne, -⟩ := h1all
  obtain ⟨-, -, -, -, -, hdecp, -⟩ := h2all
  obtain ⟨h4k, -, -, zbs, -, -, h4⟩ := h4all
  obtain ⟨s, θc, hθc, hsum⟩ := hdecp θs hθs
  have hex : ∀ c, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, c ∈ s → P.RestrictsToSlice Q.sliceMap (θc c) δ := fun c => by
    by_cases hc : c ∈ s
    · obtain ⟨δ, hδ⟩ := exists_restrictedDerivation Q zbs h4 (θc c) (hθc c hc).1
      exact ⟨δ, fun _ => hδ⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose δc hδc using hex
  have hθcR : ∀ c ∈ s, ∀ z ∈ P.chart.R, θc c z ∈ P.chart.R := fun c hc z hz =>
    (foliationLogDerivations_subset_chartFoliationLogDerivations P hP (hθc c hc).1.1).2.1 z hz
  refine ⟨∑ c ∈ s, δc c, ?_, ?_⟩
  · intro z hz hzR hθz
    rw [derivation_sum_apply, hsum, derivation_sum_apply, sliceMapExtendByZero_sum_of_mem P Q.sliceMap s _ (fun c hc => hθcR c hc z hzR)]
    exact Finset.sum_congr rfl (fun c hc => hδc c hc z hz hzR (hθcR c hc z hzR))
  · refine Submodule.sum_mem _ (fun c hc => ?_)
    set zc := laurentMonomial (P.sliceScaledBoundary Q.sliceMap) c with hzc
    have hz0 : zc ≠ 0 := hzne c
    have hK : ∀ f ∈ P.sliceField Q.sliceMap, (zc⁻¹ • δc c) f ∈ P.sliceField Q.sliceMap := fun f hf => by
      rw [Derivation.smul_apply, smul_eq_mul]
      exact h4k (θc c) (hθc c hc).1 c (hθc c hc).2 (δc c) (hδc c hc) f hf
    have hmemF : derivationRestrictSubfield (zc⁻¹ • δc c) (P.sliceField Q.sliceMap) hK ∈ P.sliceFoliation Q.sliceMap :=
      Submodule.subset_span ⟨θc c, (hθc c hc).1, c, (hθc c hc).2, δc c, hδc c hc, fun f => by
        rw [derivationRestrictSubfield_apply, Derivation.smul_apply, smul_eq_mul]⟩
    have hgen : zc⁻¹ • δc c ∈ extendedFoliation (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) :=
      Submodule.subset_span ⟨_, hmemF, fun a => by rw [derivationRestrictSubfield_apply]⟩
    have e : δc c = zc • (zc⁻¹ • δc c) := by rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
    rw [e]; exact Submodule.smul_mem _ _ hgen

set_option maxHeartbeats 4000000 in

theorem extendedFoliation_le_span_conjDerivation {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) :
    extendedFoliation (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) ≤ Submodule.span Q.sliceAmbient {η | ∃ θ ∈ P.sliceTangentDerivations, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient,
                     P.RestrictsToSlice Q.sliceMap θ δ ∧ η = conjDerivation Q.galoisTwist δ} := by
  obtain ⟨-, hSl, -, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  set S := Submodule.span Q.sliceAmbient {η | ∃ θ ∈ P.sliceTangentDerivations, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient,
      P.RestrictsToSlice Q.sliceMap θ δ ∧ η = conjDerivation Q.galoisTwist δ} with hS
  have hgK : ∀ x ∈ P.sliceField Q.sliceMap, Q.galoisTwist x = x := fun x hx => Q.galoisTwist.commutes ⟨x, hx⟩
  have hgsK : ∀ x ∈ P.sliceField Q.sliceMap, Q.galoisTwist.symm x = x := fun x hx => Q.galoisTwist.symm.commutes ⟨x, hx⟩
  have stepA : ∀ Dd ∈ P.sliceFoliation Q.sliceMap, ∃ η ∈ S, ∀ a : P.sliceField Q.sliceMap, η a = Dd a := by
    intro Dd hD
    induction hD using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨θ, hθ, c, -, δ, hδ, hx⟩ := hx
      refine ⟨(Q.galoisTwist (laurentMonomial (P.sliceScaledBoundary Q.sliceMap) c))⁻¹ • conjDerivation Q.galoisTwist δ,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, hθ, δ, hδ, rfl⟩), fun a => ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, conjDerivation_apply, hgsK _ a.2, ← map_inv₀, ← map_mul, ← hx a,
        hgK _ (x a).2]
    | zero => exact ⟨0, S.zero_mem, fun a => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨η1, h1, e1⟩ := hx
      obtain ⟨η2, h2, e2⟩ := hy
      exact ⟨η1 + η2, S.add_mem h1 h2, fun a => by
        rw [Derivation.add_apply, e1, e2, Derivation.add_apply, IntermediateField.coe_add]⟩
    | smul κ x _ hx =>
      obtain ⟨η, h, e⟩ := hx
      exact ⟨(κ : Q.sliceAmbient) • η, S.smul_mem _ h, fun a => by
        rw [Derivation.smul_apply, e, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, IntermediateField.coe_mul]⟩
  intro θ hθ
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Dd, hD, hxD⟩ := hx
    obtain ⟨η, hη, e⟩ := stepA Dd hD
    have hxη : x = η := derivation_ext_of_sliceLocalRing P Q.sliceMap hSl x η (fun w hw =>
      (hxD ⟨w, IntermediateField.subset_adjoin k _ hw⟩).trans (e ⟨w, IntermediateField.subset_adjoin k _ hw⟩).symm)
    rw [hxη]; exact hη
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul a x _ hx => exact S.smul_mem a hx

end Q

end Foliation.AllRanks.Local.Slicing
