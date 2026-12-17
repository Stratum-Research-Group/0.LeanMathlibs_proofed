import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairsOfRestrictedPairs
import Desingularization.LogResolution.IsometricExtensions.NormAlgHom
import Desingularization.LogResolution.IsometricExtensions.NormOfRoots
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
open scoped NNReal Cardinal
open Polynomial

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

private lemma norm_algEquiv_apply_of_isClosed [CompleteSpace Q] (L : Subfield Q) (hL : IsClosed (L : Set Q))
    (M : IntermediateField L Q) [FiniteDimensional L M] (σ : M ≃ₐ[L] M) (y : M) :
    ‖((σ y : M) : Q)‖ = ‖(y : Q)‖ := by
  by_cases hnt : ∃ a ∈ L, a ≠ 0 ∧ ‖a‖ ≠ 1
  · exact Desingularization.LogResolution.FiberSystems.MatrixDistance.norm_algHom_apply_eq L hL hnt M (M.val.comp σ.toAlgHom) y
  · push Not at hnt
    have htr : ∀ c : L, c ≠ 0 → ‖algebraMap L Q c‖ = 1 := fun c hc =>
      hnt c c.2 (fun h => hc (Subtype.ext h))
    have key : ∀ z : M, z ≠ 0 → ‖(z : Q)‖ = 1 := by
      intro z hz
      have hint : IsIntegral L (z : Q) := (IsIntegral.of_finite L z).map M.val
      have hz' : (z : Q) ≠ 0 := fun h => hz (Subtype.ext h)
      exact Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph.norm_eq_one_of_isRoot_of_trivialNorm (algebraMap L Q) htr _ hz' (minpoly L (z : Q))
        (minpoly.monic hint) (by rw [← aeval_def]; exact minpoly.aeval L _)
        (minpoly.coeff_zero_ne_zero hint hz')
    by_cases hy : y = 0
    · simp [hy]
    · rw [key y hy, key _ (by simpa using hy)]

end

section

variable {Q : Type u} [Field Q] [IsAlgClosed Q]

private lemma exists_algEquiv_extending_of_fixes_inter (L : Subfield Q) {F₀ : Type u} [Field F₀] [Algebra F₀ Q]
    (hF : Set.range (algebraMap F₀ Q) ⊆ (L : Set Q)) (E : IntermediateField F₀ Q) [FiniteDimensional F₀ E]
    [IsGalois F₀ E] (g : E ≃ₐ[F₀] E) (hg : ∀ x : E, (x : Q) ∈ L → g x = x) :
    ∃ (M : IntermediateField L Q) (_ : FiniteDimensional L M) (hEM : ∀ x ∈ E, x ∈ M) (σ : M ≃ₐ[L] M),
      ∀ x : E, ((σ ⟨x, hEM x x.2⟩ : M) : Q) = ((g x : E) : Q) := by
  obtain ⟨f, hfs, hfsp⟩ := IsGalois.is_separable_splitting_field (F := F₀) (E := E)
  let φ : F₀ →+* L := (algebraMap F₀ Q).codRestrict L (fun c => hF ⟨c, rfl⟩)
  have hcomp : (algebraMap L Q).comp φ = algebraMap F₀ Q := by ext; rfl
  let f' : L[X] := f.map φ
  have hroots : f'.rootSet Q = f.rootSet Q := by
    simp only [f', Polynomial.rootSet, Polynomial.aroots, Polynomial.map_map, hcomp]
  let M : IntermediateField L Q := IntermediateField.adjoin L (f'.rootSet Q)
  have hspl : (f'.map (algebraMap L Q)).Splits := IsAlgClosed.splits _
  have : f'.IsSplittingField L M := IntermediateField.adjoin_rootSet_isSplittingField hspl
  have : FiniteDimensional L M := IsSplittingField.finiteDimensional M f'
  have : IsGalois L M := IsGalois.of_separable_splitting_field (p := f') (hfs.map)
  have hEM : ∀ x ∈ E, x ∈ M := by
    have hadj := IsSplittingField.adjoin_rootSet_eq_range E f E.val
    intro x hx
    have hx' : x ∈ Algebra.adjoin F₀ (f.rootSet Q) := by
      rw [hadj]; exact ⟨⟨x, hx⟩, rfl⟩
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin L _ (hroots ▸ hy)
    | algebraMap c => exact M.algebraMap_mem (φ c)
    | add y z _ _ hy hz => exact M.add_mem hy hz
    | mul y z _ _ hy hz => exact M.mul_mem hy hz
  let ιEM : E →+* M :=
    { toFun := fun y => ⟨y, hEM y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : (M ≃ₐ[L] M) → (E →ₐ[F₀] Q) := fun τ =>
    { toRingHom := (M.val : M →+* Q).comp ((τ : M →+* M).comp ιEM)
      commutes' := fun c => by
        have e : ιEM (algebraMap F₀ E c) = algebraMap L M (φ c) := Subtype.ext rfl
        change ((τ (ιEM (algebraMap F₀ E c)) : M) : Q) = _
        rw [e, τ.commutes]; rfl }
  have hres : ∀ (τ : M ≃ₐ[L] M) (y : E), ((τ (ιEM y) : M) : Q) ∈ E := by
    intro τ y
    have hm : ((τ (ιEM y) : M) : Q) ∈ (ψ τ).fieldRange := ⟨y, rfl⟩
    rw [AlgHom.fieldRange_of_normal (ψ τ)] at hm
    exact hm
  let ψE : (M ≃ₐ[L] M) → (E →ₐ[F₀] E) := fun τ =>
    { toFun := fun y => ⟨((τ (ιEM y) : M) : Q), hres τ y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext ((ψ τ).commutes c) }
  let H : Subgroup (E ≃ₐ[F₀] E) :=
    { carrier := {g' | ∃ τ : M ≃ₐ[L] M, ∀ y : E, ((τ (ιEM y) : M) : Q) = ((g' y : E) : Q)}
      one_mem' := ⟨1, fun y => rfl⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
        refine ⟨τ₁ * τ₂, fun y => ?_⟩
        have e : τ₂ (ιEM y) = ιEM (g₂ y) := Subtype.ext (h₂ y)
        change ((τ₁ (τ₂ (ιEM y)) : M) : Q) = _
        rw [e, h₁]; rfl
      inv_mem' := by
        rintro g₁ ⟨τ, h⟩
        refine ⟨τ⁻¹, fun y => ?_⟩
        have e : τ (ιEM (g₁⁻¹ y)) = ιEM y := by
          apply Subtype.ext; rw [h]; exact congrArg Subtype.val (g₁.apply_symm_apply y)
        change ((τ.symm (ιEM y) : M) : Q) = _
        rw [← e, AlgEquiv.symm_apply_apply]; rfl }
  have hfixL : ∀ x ∈ IntermediateField.fixedField H, (x : Q) ∈ L := by
    intro x hx
    have hfix : ∀ τ : M ≃ₐ[L] M, τ (ιEM x) = ιEM x := by
      intro τ
      let g' : E ≃ₐ[F₀] E := AlgEquiv.ofBijective (ψE τ) (AlgHom.bijective _)
      have hg' : g' ∈ H := ⟨τ, fun y => rfl⟩
      have := (IntermediateField.mem_fixedField_iff H x).1 hx g' hg'
      exact Subtype.ext (show ((g' x : E) : Q) = (x : Q) from congrArg Subtype.val this)
    have hb := (IsGalois.mem_bot_iff_fixed (ιEM x)).2 hfix
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hb
    have : (x : Q) = c := (congrArg Subtype.val hc).symm
    rw [this]; exact c.2
  have hgH : g ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx => hg x (hfixL x hx)
  obtain ⟨τ, hτ⟩ := hgH
  exact ⟨M, inferInstance, hEM, τ, hτ⟩

end

theorem galoisAutomorphismExtendsIsometrically : GaloisAutomorphismExtendsIsometrically.{u} := by
  intro Q _ _ hQ F₀ _ _ L E hF hcl hfin hgal g hg
  have := hQ.ac
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨M, hMf, hEM, σ, hσ⟩ := exists_algEquiv_extending_of_fixes_inter L hF E g hg
  let σ' : M.toSubfield →+* Q :=
    { toFun := fun x => ((σ ⟨x.1, x.2⟩ : M) : Q)
      map_one' := by change ((σ 1 : M) : Q) = 1; simp
      map_mul' := fun a b => by
        change ((σ (⟨a.1, a.2⟩ * ⟨b.1, b.2⟩) : M) : Q) = _; rw [map_mul]; rfl
      map_zero' := by change ((σ 0 : M) : Q) = 0; simp
      map_add' := fun a b => by
        change ((σ (⟨a.1, a.2⟩ + ⟨b.1, b.2⟩) : M) : Q) = _; rw [map_add]; rfl }
  have hiso : ∀ x, ‖σ' x‖ = ‖(x : Q)‖ := fun x => norm_algEquiv_apply_of_isClosed L hcl M σ ⟨x.1, x.2⟩
  have hrange : Set.range σ' = (M.toSubfield : Set Q) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact (σ ⟨x.1, x.2⟩).2
    · intro hy
      refine ⟨⟨(σ.symm ⟨y, hy⟩ : M), (σ.symm ⟨y, hy⟩).2⟩, ?_⟩
      change ((σ (σ.symm ⟨y, hy⟩) : M) : Q) = y
      simp
  obtain ⟨h, hh, hhσ⟩ := Desingularization.LogResolution.FiberSystems.isometryExtends Q hQ M.toSubfield σ' hiso (Or.inr hrange)
  refine ⟨h, hh, fun x => ?_, fun y hy => ?_⟩
  · rw [show (x : Q) = ((⟨x, hEM x x.2⟩ : M.toSubfield) : Q) from rfl, hhσ]
    exact hσ x
  · have hyM : y ∈ M := M.algebraMap_mem ⟨y, hy⟩
    rw [show y = ((⟨y, hyM⟩ : M.toSubfield) : Q) from rfl, hhσ]
    change ((σ ⟨y, hyM⟩ : M) : Q) = y
    rw [show (⟨y, hyM⟩ : M) = algebraMap L M ⟨y, hy⟩ from rfl, σ.commutes]; rfl

section

private lemma mem_of_pow_mem_of_isPBasis {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (t : Fin n → K)
    (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (kst : Subfield K) {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → kst)
    (hu : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p u) (hf : ∀ i, ∃ m, (u i : K) = t m) (z : K) (hz : z ^ p ∈ kst) : z ∈ kst := by
  classical
  choose f hf using hf
  have hp1 : 1 < p := hp.out.one_lt
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hfi : Function.Injective f := by
    intro i i' hii'
    by_contra hne
    have hu' : u i = u i' := Subtype.ext (by rw [hf, hf, hii'])
    let e : ι → (ι → Fin p) := fun i j => if j = i then ⟨1, hp1⟩ else ⟨0, hp.out.pos⟩
    have hmon : ∀ i, (∏ j, u j ^ ((e i j : Fin p) : ℕ)) = u i := by
      intro i
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
      simp [e]
    have hrep : ∀ i, u i = ∑ I, (∏ j, u j ^ (I j : ℕ)) * (if I = e i then (1 : kst) else 0) ^ p := by
      intro i
      rw [Finset.sum_eq_single (e i) (fun I _ hI => by simp [hI, zero_pow hp0]) (by simp)]
      simp [hmon]
    have h1 := (hu (u i)).unique (hrep i) (hu' ▸ hrep i')
    have h2 := congrFun h1 (e i)
    have hei : e i ≠ e i' := by
      intro h
      have := congrFun h i
      simp [e] at this
      exact hne this
    simp [hei] at h2
  obtain ⟨a, ha, -⟩ := hu ⟨z ^ p, hz⟩
  let ext : (ι → Fin p) → (Fin n → Fin p) := fun I => Function.extend f I (fun _ => ⟨0, hp.out.pos⟩)
  have hext : ∀ I i, ext I (f i) = I i := fun I i => hfi.extend_apply I _ i
  have hexti : Function.Injective ext := by
    intro I I' h; funext i
    have := congrFun h (f i); rwa [hext, hext] at this
  have hext0 : ∀ I, ∀ m ∉ Set.range f, ext I m = ⟨0, hp.out.pos⟩ := fun I m hm =>
    Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hm ⟨i, hi⟩)
  have hmonK : ∀ I, ((∏ i, u i ^ (I i : ℕ) : kst) : K) = ∏ m, t m ^ (ext I m : ℕ) := by
    intro I
    push_cast
    refine Fintype.prod_of_injective f hfi _ _ (fun m hm => by rw [hext0 I m hm]; simp) fun i => ?_
    rw [hf, hext]
  let b : (Fin n → Fin p) → K := Function.extend ext (fun I => (a I : K)) 0
  have hb : z ^ p = ∑ J, (∏ m, t m ^ (J m : ℕ)) * b J ^ p := by
    have := congrArg Subtype.val ha
    push_cast at this
    rw [this]
    refine Fintype.sum_of_injective ext hexti _ _ (fun J hJ => ?_) fun I => ?_
    · have : b J = 0 := by
        simp only [b]; rw [Function.extend_apply' _ _ _ (fun ⟨I, hI⟩ => hJ ⟨I, hI⟩)]; rfl
      rw [this, zero_pow hp0, mul_zero]
    · have : b (ext I) = a I := hexti.extend_apply _ _ I
      rw [this, ← hmonK]; push_cast; rfl
  let δ : (Fin n → Fin p) → K := fun J => if J = fun _ => ⟨0, hp.out.pos⟩ then z else 0
  have hδ : z ^ p = ∑ J, (∏ m, t m ^ (J m : ℕ)) * δ J ^ p := by
    rw [Finset.sum_eq_single (fun _ => ⟨0, hp.out.pos⟩)
      (fun J _ hJ => by simp only [δ, if_neg hJ]; rw [zero_pow hp0, mul_zero]) (by simp)]
    simp only [δ, if_pos rfl]
    simp
  have hbd := (ht (z ^ p)).unique hb hδ
  have h0 : ext (fun _ => ⟨0, hp.out.pos⟩) = fun _ => ⟨0, hp.out.pos⟩ := by
    funext m
    by_cases hm : m ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hm; rw [hext]
    · exact hext0 _ m hm
  have hz' : z = a (fun _ => ⟨0, hp.out.pos⟩) := by
    have e1 := congrFun hbd (fun _ => ⟨0, hp.out.pos⟩)
    simp only [δ, if_pos rfl] at e1
    rw [← e1, ← h0]
    exact hexti.extend_apply _ _ _
  rw [hz']; exact (a _).2

end

section
variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem kappaImage_subset_coeffField [CharP k p] : KappaImageSubsetCoeffField k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs x hx
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have he'' : Y.T.an.e'' = 0 := by
    rw [Y.e''_eq, he, hjs, max_self]; simp
  have hfm : ∀ i, ∃ m, ((Sum.elim Y.T.an.s0 Y.T.an.ss i : Y.T.an.kst) : K) = t m := by
    rintro (i | b)
    · obtain ⟨i', hi'⟩ := Y.T.s0_mem i
      exact ⟨Fin.castLE hj (Fin.cast Y.T.l_eqj i'), by
        rw [Sum.elim_inl, hi', ← Y.tb_eq]; exact congrArg Y.T.tb (Fin.ext rfl)⟩
    · exact absurd b.2 (by omega)
  have hdesc : ∀ b : ℕ, x ^ p ^ b ∈ Y.T.an.kst → x ∈ Y.T.an.kst := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      intro hb
      refine ih (mem_of_pow_mem_of_isPBasis p t hF.pb Y.T.an.kst _ Y.T.an.pbst hfm _ ?_)
      rw [← pow_mul, ← pow_succ]; exact hb
  have hxk : x ∈ Y.T.an.kst := hdesc _ (Y.T.an.kapq_le x (by rw [Y.T.kapG]; exact hx))
  let φ : Y.T.an.kst →+* P := (η : K →+* P).comp Y.T.an.kst.subtype
  let ψ : Y.T.an.kst →+* P := Y.T.K'.subtype.comp Y.T.an.al
  let ρn : ℝ≥0 := ⟨max Y.T.an.ρ0 0, le_max_right _ _⟩
  have hρn : ρn < 1 := by
    rw [← NNReal.coe_lt_coe]; exact max_lt Y.T.an.ρ0_lt one_pos
  have hφψ : φ = ψ := by
    refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p Y.T.an.kst P (Sum.elim Y.T.an.s0 Y.T.an.ss) Y.T.an.pbst
      (fun x => ‖x‖₊) (fun x y => ?_) (fun x y => nnnorm_mul_le x y) (fun x => (nnnorm_pow x p).le)
      (fun x h => nnnorm_eq_zero.1 h) φ ψ ρn hρn (fun c => ?_) (fun c => ?_) (fun c => ?_) ?_
    · rw [← NNReal.coe_le_coe]; push_cast; exact IsUltrametricDist.norm_add_le_max x y
    · rw [← NNReal.coe_le_coe]; push_cast
      by_cases hc : c = 0
      · simp [hc]
      · exact (Y.T.an.triv c c.2 (fun h => hc (Subtype.ext h))).le
    · rw [← NNReal.coe_le_coe]; push_cast; exact Y.T.an.al_le c
    · show ‖φ c - ψ c‖₊ ≤ ρn
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (Y.T.an.al_lnk c).trans (le_max_left _ _)
    · rintro (i | b)
      · exact (Y.T.an.al_s0 i).symm
      · exact absurd b.2 (by omega)
  have := RingHom.congr_fun hφψ ⟨x, hxk⟩
  change η x = ((Y.T.an.al ⟨x, hxk⟩ : Y.T.K') : P) at this
  rw [this]; exact (Y.T.an.al ⟨x, hxk⟩).2

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
