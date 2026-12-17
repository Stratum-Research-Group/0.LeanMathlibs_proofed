import Desingularization.SemistableReduction.SeriesFamilies.SubstRenameCompatibility
import Desingularization.SemistableReduction.SeriesFamilies.Flatten
import Desingularization.SemistableReduction.SeriesFamilies.SeparablyGeneratedExt
import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_algHom_word (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) : ∃ τ : K →ₐ[k] MvPowerSeries (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ K, ∀ f, τ f = (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f := by
  induction l with
  | nil =>
    refine ⟨IsScalarTower.toAlgHom k K _, fun f => ?_⟩
    show (IsScalarTower.toAlgHom k K (MvPowerSeries Empty K)) f = C f
    rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  | cons p l ih =>
    obtain ⟨τ, h⟩ := ih
    exact ⟨(Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom p.τ).comp τ, fun f => by
      show Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom p.τ (τ f) = _root_.Desingularization.SemistableReduction.BallPresentations.compExpand p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f
      rw [h, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom]⟩

theorem mapSeries_C_eq {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (c : K) :
    Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (σ' := σ₂) τ₁ (C c) = _root_.MvPowerSeries.rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ c) := by
  rw [← Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom τ₁ (fun f => (C f : MvPowerSeries σ₂ K)) c]
  exact Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C τ₁ _ c rfl

theorem doubleCoord_C_mul_one_add {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f c : K)
    (s : σ₂) (h : τ₂ f = C c * (1 + X s)) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁ τ₂ f = _root_.MvPowerSeries.rename (Function.Embedding.inl : σ₁ ↪ σ₁ ⊕ σ₂) (τ₁ c) * (1 + X (Sum.inr s)) := by
  rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom, h, map_mul, map_add, map_one, Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom_X, Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.mapSeries_C_eq]

theorem subst_C_mul_one_add {σ₁ σ₂ : Type} {a : σ₁ → MvPowerSeries σ₂ K} (ha : HasSubst a) (c : K) (s : σ₁) :
    subst a (C c * (1 + X s) : MvPowerSeries σ₁ K) = C c * (1 + a s) := by
  rw [← substAlgHom_apply ha, map_mul, map_add, map_one, substAlgHom_apply, substAlgHom_apply, subst_X ha, subst_C]

theorem subst_rename_map' (i : K →ₐ[k] K') {σ τ ρ ρ' : Type} (S : σ → τ) [Filter.TendstoCofinite S]
    (S₂ : ρ → ρ') [Filter.TendstoCofinite S₂]
    {a : σ → MvPowerSeries ρ K} {a' : τ → MvPowerSeries ρ' K'} (ha : HasSubst a) (ha' : HasSubst a')
    (h : ∀ s, a' (S s) = _root_.MvPowerSeries.rename S₂ (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (a s))) (F : MvPowerSeries σ K) :
    subst a' (_root_.MvPowerSeries.rename S (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i F)) = _root_.MvPowerSeries.rename S₂ (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (subst a F)) := by
  rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.subst_rename S ha', Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.mapCoeffs_eq_map, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.mapCoeffs_eq_map, map_subst ha, rename_eq_subst,
    subst_comp_subst_apply (ha.map _) (HasSubst.X_comp S₂)]
  congr 1
  funext s
  rw [h, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.mapCoeffs_eq_map, rename_eq_subst]

theorem coeffsIn_bot_X {L : Type u} [Field L] [Algebra k L] {σ : Type} (s : σ) :
    _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k L) : Set L) (X s : MvPowerSeries σ L) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

theorem coeffsIn_bot_rename_map (i : K →ₐ[k] K') {σ τ : Type} (S : σ ↪ τ) (F : MvPowerSeries σ K)
    (hF : _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) F ∧ constantCoeff F = 0) :
    _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (_root_.MvPowerSeries.rename S (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i F)) ∧ constantCoeff (_root_.MvPowerSeries.rename S (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i F)) = 0 := by
  refine ⟨fun d => ?_, ?_⟩
  · by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [coeff_embDomain_rename, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.coeff_mapCoeffs]
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hF.1 d₀)
      exact Algebra.mem_bot.2 ⟨c, by rw [← hc, AlgHom.commutes]⟩
    · rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.coeff_rename_eq_zero_of_not_embDomain _ _ _ hex]; exact Subalgebra.zero_mem _
  · rw [← coeff_zero_eq_constantCoeff_apply]
    have : (0 : τ →₀ ℕ) = Finsupp.embDomain S 0 := by simp
    rw [this, coeff_embDomain_rename, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.coeff_mapCoeffs, coeff_zero_eq_constantCoeff_apply, hF.2, map_zero]

theorem absorb_of_adjoin_eq_top (i : K →ₐ[k] K') (S₀ : Set K') (hS₀ : IntermediateField.adjoin k (Set.range i ∪ S₀) = ⊤)
    {σ₁ σ₂ σ₃ σ₁' σ₂' σ₃' : Type} (e₁ : σ₁ ↪ σ₁') (e₂ : σ₂ ↪ σ₂') (e₃ : σ₃ ↪ σ₃')
    (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (τ₃ : K → MvPowerSeries σ₃ K)
    (τ₁' : K' →ₐ[k] MvPowerSeries σ₁' K') (τ₂' : K' →ₐ[k] MvPowerSeries σ₂' K')
    (τ₃' : K' →ₐ[k] MvPowerSeries σ₃' K')
    (h₁ : ∀ x, τ₁' (i x) = _root_.MvPowerSeries.rename e₁ (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (τ₁ x))) (h₂ : ∀ x, τ₂' (i x) = _root_.MvPowerSeries.rename e₂ (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (τ₂ x)))
    (h₃ : ∀ x, τ₃' (i x) = _root_.MvPowerSeries.rename e₃ (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (τ₃ x)))
    (φ : σ₃ → MvPowerSeries (σ₁ ⊕ σ₂) K) (φ' : σ₃' → MvPowerSeries (σ₁' ⊕ σ₂') K')
    (hφ : HasSubst φ) (hφ' : HasSubst φ')
    (hφφ : ∀ s, φ' (e₃ s) = _root_.MvPowerSeries.rename (e₁.sumMap e₂) (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (φ s)))
    (habs : ∀ x, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁ τ₂ x = subst φ (τ₃ x))
    (hS : ∀ f ∈ S₀, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂' f = subst φ' (τ₃' f)) : ∀ f, _root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂' f = subst φ' (τ₃' f) := by
  let Ψ₁ : K' →ₐ[k] MvPowerSeries (σ₁' ⊕ σ₂') K' := (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ₁').comp τ₂'
  let Ψ₂ : K' →ₐ[k] MvPowerSeries (σ₁' ⊕ σ₂') K' := ((substAlgHom hφ').restrictScalars k).comp τ₃'
  have hΨ₁ : ∀ f, Ψ₁ f = _root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂' f := fun f => (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_eq_flattenMapAlgHom τ₁' τ₂' f).symm
  have hΨ₂ : ∀ f, Ψ₂ f = subst φ' (τ₃' f) := fun f => by
    rw [← substAlgHom_apply hφ']; rfl
  have key : Ψ₁ = Ψ₂ := by
    refine Desingularization.SemistableReduction.BallFamilies.DeformationExtension.algHom_ext_of_adjoin_eq_top (Set.range i ∪ S₀) Ψ₁ Ψ₂ hS₀ ?_
    rintro f (⟨x, rfl⟩ | hf)
    · rw [hΨ₁, hΨ₂, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_apply_eq_rename_mapCoeffs i e₁ e₂ τ₁ τ₂ τ₁' τ₂' h₁ h₂ x, habs, h₃,
        Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.subst_rename_map' i e₃ (e₁.sumMap e₂) hφ hφ' hφφ]
    · rw [hΨ₁, hΨ₂]; exact hS f hf
  intro f
  rw [← hΨ₁, key, hΨ₂]
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem forall₂_exists_mem_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem induced_rank_eq {i : K →ₐ[k] K'} {ι : Type} {v : ι → K'} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {p' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'} (h : Desingularization.SemistableReduction.Cubes.InducesFixing i v p p') :
    p'.N = p.N := by
  obtain ⟨hq, -⟩ := h.1
  exact hq

theorem induced_coord_eq {i : K →ₐ[k] K'} {ι : Type} {v : ι → K'} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {p' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'} (h : Desingularization.SemistableReduction.Cubes.InducesFixing i v p p') :
    ∃ hq : p'.N = p.N, ∀ x, p'.τ (i x) = _root_.MvPowerSeries.rename (finCongr hq).symm.toEmbedding (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (p.τ x)) := by
  obtain ⟨⟨hq, -, -, hqτ⟩, -⟩ := h
  refine ⟨hq, fun x => ?_⟩
  ext d
  obtain ⟨_, hd⟩ := hqτ ⟨x, Algebra.mem_top⟩ d
  have hd' := Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.eq_embDomain_equivMapDomain_symm (finCongr hq).symm d
  rw [Equiv.symm_symm] at hd'
  conv_rhs => rw [hd']
  rw [coeff_embDomain_rename, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.coeff_mapCoeffs]
  exact hd

theorem rename_C_of_embedding {L : Type*} [CommSemiring L] {α β : Type} (e : α ↪ β) (r : L) :
    _root_.MvPowerSeries.rename e (C r : MvPowerSeries α L) = C r := rename_C _ r

theorem rename_congr' {L : Type u} [Field L] {σ τ : Type} {f g : σ → τ} [Filter.TendstoCofinite f]
    [Filter.TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ L) : _root_.MvPowerSeries.rename f p = _root_.MvPowerSeries.rename g p := by
  subst h; rfl

def wordVarsEquiv : (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) → (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')) →
    List.Forall₂ (fun (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (p' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K') => p'.N = p.N) l l' → ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ ≃ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').σ)
  | [], [], _ => Equiv.refl Empty
  | _ :: l, _ :: l', h => Equiv.sumCongr (finCongr (List.forall₂_cons.1 h).1.symm) (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.wordVarsEquiv l l' (List.forall₂_cons.1 h).2)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

variable (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K')

theorem word_coord_image {l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)} {l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')} (hl : List.Forall₂ (Desingularization.SemistableReduction.Cubes.InducesFixing i v) l l') (x : K) :
    (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ (i x) = _root_.MvPowerSeries.rename (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.wordVarsEquiv l l' (hl.imp fun _ _ h => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.induced_rank_eq h)).toEmbedding (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ x)) := by
  induction hl generalizing x with
  | nil =>
    rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.mapCoeffs_eq_map]
    show (C (i x) : MvPowerSeries (_root_.Desingularization.SemistableReduction.BallPresentations.composeList ([] : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'))).σ K') =
      _root_.MvPowerSeries.rename _ (MvPowerSeries.map (i : K →+* K') (C x : MvPowerSeries (_root_.Desingularization.SemistableReduction.BallPresentations.composeList ([] : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))).σ K))
    rw [map_C]; exact (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.rename_C_of_embedding _ _).symm
  | @cons p p' l l' hpp hll ih =>
    obtain ⟨hq, hτ⟩ := Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.induced_coord_eq hpp
    show _root_.Desingularization.SemistableReduction.BallPresentations.compExpand p'.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ (i x) = _
    rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_apply_eq_rename_mapCoeffs i (finCongr hq).symm.toEmbedding (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.wordVarsEquiv l l' (hll.imp fun _ _ h => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.induced_rank_eq h)).toEmbedding
      p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ p'.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ hτ ih x]
    refine @rename_congr' _ _ _ _ _ _ _ (Filter.TendstoCofinite.embedding _) ?_ _
    funext s
    cases s <;> rfl

theorem word_coord_new_variable {l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)} {l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')} (hl : List.Forall₂ (Desingularization.SemistableReduction.Cubes.InducesFixing i v) l l') (a : ι) :
    (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ (v a) = C (v a) := by
  induction hl with
  | nil => rfl
  | @cons p p' l l' hpp hll ih =>
    show _root_.Desingularization.SemistableReduction.BallPresentations.compExpand p'.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ (v a) = _
    rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C p'.τ _ _ ih, hpp.2 a, rename_C]; rfl

variable {j j' : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (G' : _root_.Desingularization.LogRegularModels.TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)
  (tor' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')

theorem torus_coords_all' (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = Desingularization.SemistableReduction.BallFamilies.cubeGradedPiece i G v l e)
    (hN : tor.N = j) (hN' : tor'.N = j')
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ b : Fin tor.N, (1 + X b) ^ (-l (Fin.cast hN b)).toNat =
      C f * ∏ b : Fin tor.N, (1 + X b) ^ (l (Fin.cast hN b)).toNat)
    (hτ' : ∀ l : Fin j' → ℤ, ∀ f ∈ G'.pc l, tor'.τ f * ∏ b : Fin tor'.N, (1 + X b) ^ (-l (Fin.cast hN' b)).toNat =
      C f * ∏ b : Fin tor'.N, (1 + X b) ^ (l (Fin.cast hN' b)).toNat) (x : K) :
    tor'.τ (i x) = _root_.MvPowerSeries.rename (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (tor.τ x)) := by
  let Ψ : K →ₐ[k] MvPowerSeries (Fin tor'.N) K' :=
    ((_root_.MvPowerSeries.rename (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') : MvPowerSeries (Fin tor.N) K' →ₐ[K'] _).restrictScalars k).comp
      ((MvPowerSeries.mapAlgHom i).comp tor.τ)
  have hΨ : ∀ y, Ψ y = _root_.MvPowerSeries.rename (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (tor.τ y)) := by
    intro y; rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.mapCoeffs_eq_map]; rfl
  have key : tor'.τ.comp i = Ψ := by
    refine Desingularization.SemistableReduction.BallFamilies.DeformationExtension.algHom_ext_of_adjoin_eq_top _ _ _ (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.adjoin_gradedPieces_eq_top G) ?_
    intro f hf
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
    rw [AlgHom.comp_apply, hΨ, Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.expand_map_eq_rename_mapCoeffs_of_mem_gradedPiece i v G G' σ tor tor' hpc hN hN' hτ hτ' l f hl]
  rw [← hΨ, ← key, AlgHom.comp_apply]

def extendedSubst {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) : Fin n' ⊕ W' → MvPowerSeries Q L :=
  Sum.elim (fun b => Sum.elim (fun m => φE (Sum.inl (Fin.cast hN.symm m))) sp (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN' b))
    (fun s => φE (Sum.inr (E₂.symm s)))

theorem extendedSubst_sumMap {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (w : Fin n ⊕ W) :
    Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ φE sp ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN').sumMap E₂.toEmbedding w) = φE w := by
  cases w with
  | inl b =>
    show Sum.elim _ sp (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN' ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inl (finCongr hN b)))) = _
    rw [Equiv.apply_symm_apply]
    show φE (Sum.inl (Fin.cast hN.symm (Fin.cast hN b))) = _
    simp
  | inr s =>
    show φE (Sum.inr (E₂.symm (E₂ s))) = _
    rw [Equiv.symm_apply_apply]

theorem extendedSubst_inl_inr {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (a : ι) :
    Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ φE sp (Sum.inl ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))) = sp a := by
  show Sum.elim _ sp (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN' ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))) = _
  rw [Equiv.apply_symm_apply]; rfl

theorem extendedSubst_forall {n n' : ℕ} (hN : n = j) (hN' : n' = j') {W W' Q : Type} {L : Type u} [Field L] (E₂ : W ≃ W')
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (P : MvPowerSeries Q L → Prop)
    (h1 : ∀ w, P (φE w)) (h2 : ∀ a, P (sp a)) : ∀ w', P (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ φE sp w') := by
  rintro (b | s)
  · show P (Sum.elim _ sp (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN' b))
    cases Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN' b with
    | inl m => exact h1 _
    | inr a => exact h2 a
  · exact h1 _
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def newVariableIndex {ι : Type} [Fintype ι] {j j' : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (tor' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K') (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'))
    (hN' : tor'.N = j') (a : ι) : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ :=
  Sum.inl ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))

theorem extendedSubst_newVariable {ι : Type} [Fintype ι] {j j' n : ℕ} (σ : Fin j' ≃ Fin j ⊕ ι) (tor' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K') (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'))
    (hN : n = j) (hN' : tor'.N = j') {W Q : Type} {L : Type u} [Field L] (E₂ : W ≃ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').σ)
    (φE : Fin n ⊕ W → MvPowerSeries Q L) (sp : ι → MvPowerSeries Q L) (a : ι) :
    Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ φE sp (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a) = sp a :=
  Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_inl_inr σ hN hN' E₂ φE sp a

theorem coeffsIn_bot_X_and_constantCoeff {L : Type u} [Field L] [Algebra k L] {Q : Type} (a : Q) :
    _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k L) : Set L) (X a : MvPowerSeries Q L) ∧ constantCoeff (X a : MvPowerSeries Q L) = 0 :=
  ⟨Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_X a, by simp⟩

theorem multiplicative_law_coeffs_bot {L : Type u} [Field L] [Algebra k L] {Q : Type} (a b : Q) :
    _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k L) : Set L) (X a + X b + X a * X b : MvPowerSeries Q L) ∧
      constantCoeff (X a + X b + X a * X b : MvPowerSeries Q L) = 0 := by
  refine ⟨(Desingularization.SemistableReduction.BallFamilies.FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring _ _).2 ?_, by simp⟩
  have ha := (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring _ _).1 (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_X (k := k) (L := L) a)
  have hb := (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring _ _).1 (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_X (k := k) (L := L) b)
  exact add_mem (add_mem ha hb) (mul_mem ha hb)

theorem absorption_of_extension (i : K →ₐ[k] K') (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j)
    (G' : _root_.Desingularization.LogRegularModels.TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (tor' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K') (hQ : Desingularization.SemistableReduction.BallFamilies.IsCubeVariables i v N)
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = Desingularization.SemistableReduction.BallFamilies.cubeGradedPiece i G v l e) (htor : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G tor)
    (htor' : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G' tor') (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')) :
    List.Forall₂ (Desingularization.SemistableReduction.Cubes.InducesFixing i v) l l' → (∀ p ∈ tor :: l, _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor :: l) p) →
      ∀ p' ∈ tor' :: l', _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor' :: l') p' := by
  intro hl habs p' hp'
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, hN', hτ'⟩ := htor'
  have := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).fin
  have := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).fin
  obtain ⟨A', hA'⟩ := Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.exists_algHom_word (tor' :: l')
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.wordVarsEquiv l l' (hl.imp fun _ _ h => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.induced_rank_eq h) := ⟨_, rfl⟩
  obtain ⟨Ew, hEw⟩ : ∃ Ew : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).σ ↪ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ,
      Ew = (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN').sumMap E₂.toEmbedding := ⟨_, rfl⟩
  have hti := Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.torus_coords_all' i v G G' σ tor tor' hpc hN hN' hτ hτ'
  have htv := Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.expand_cubeVariable_eq_C_mul_one_add_X i v G G' σ tor' hpc hN' hτ'
  have hAi : ∀ x, A' (i x) = _root_.MvPowerSeries.rename Ew (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ x)) := fun x => by
    rw [hA', hEw, hE₂]
    exact Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_apply_eq_rename_mapCoeffs i (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') _ tor.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ tor'.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ hti (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.word_coord_image i v hl) x
  have hAv : ∀ a, A' (v a) = C (v a) * (1 + X (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a)) :=
    fun a => by
      rw [hA']
      show _root_.Desingularization.SemistableReduction.BallPresentations.compExpand tor'.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ (v a) = _
      rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C tor'.τ _ _ (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.word_coord_new_variable i v hl a), htv a, map_mul, rename_C, map_add, map_one, rename_X]; rfl
  have hAf : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).τ = ⇑A' := funext fun f => (hA' f).symm
  have hS₀ := hQ.2.2
  unfold _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs
  rw [hAf]
  rcases List.mem_cons.1 hp' with hpt | hpl
  · rw [hpt]
    obtain ⟨⟨φ, hφc, hφ⟩, ⟨ψ, hψc, hψ⟩⟩ := habs tor (List.mem_cons_self ..)
    have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero fun s => (hφc s).2
    have hψs : HasSubst ψ := hasSubst_of_constantCoeff_zero fun s => (hψc s).2
    obtain ⟨φ', hφ'⟩ : ∃ φ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ → MvPowerSeries ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ ⊕ Fin tor'.N) K',
        φ' = Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ (fun w => _root_.MvPowerSeries.rename (Ew.sumMap (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN')) (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (φ w)))
          (fun a => X (Sum.inl (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a)) + X (Sum.inr ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))) +
            X (Sum.inl (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a)) * X (Sum.inr ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a)))) :=
      ⟨_, rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ → MvPowerSeries (Fin tor'.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ) K',
        ψ' = Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ (fun w => _root_.MvPowerSeries.rename ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN').sumMap Ew) (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (ψ w)))
          (fun a => X (Sum.inl ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))) + X (Sum.inr (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a)) +
            X (Sum.inl ((Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.cubeTorusVarEquiv σ hN').symm (Sum.inr a))) * X (Sum.inr (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a))) :=
      ⟨_, rfl⟩
    have hφc' : ∀ w, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (φ' w) ∧ constantCoeff (φ' w) = 0 := by
      rw [hφ']
      exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_forall σ hN hN' E₂ _ _ (fun F => _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') F ∧ constantCoeff F = 0) (fun w => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_rename_map i _ _ (hφc w)) (fun a => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.multiplicative_law_coeffs_bot _ _)
    have hψc' : ∀ w, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (ψ' w) ∧ constantCoeff (ψ' w) = 0 := by
      rw [hψ']
      exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_forall σ hN hN' E₂ _ _ (fun F => _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') F ∧ constantCoeff F = 0) (fun w => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_rename_map i _ _ (hψc w)) (fun a => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.multiplicative_law_coeffs_bot _ _)
    have hφs' : HasSubst φ' := hasSubst_of_constantCoeff_zero fun s => (hφc' s).2
    have hψs' : HasSubst ψ' := hasSubst_of_constantCoeff_zero fun s => (hψc' s).2
    refine ⟨⟨φ', hφc', ?_⟩, ⟨ψ', hψc', ?_⟩⟩
    · refine Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.absorb_of_adjoin_eq_top i (Set.range v) hS₀ Ew (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') Ew (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ tor.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ A' tor'.τ A'
        hAi hti hAi φ φ' hφs hφs' (fun s => by rw [hφ', hEw]; exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_sumMap σ hN hN' E₂ _ _ s) hφ ?_
      rintro _ ⟨a, rfl⟩
      rw [Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.doubleCoord_C_mul_one_add A' tor'.τ (v a) (v a) _ (htv a), hAv, Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.subst_C_mul_one_add hφs', hφ', Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_newVariable, map_mul, rename_C,
        map_add, map_one, rename_X]
      simp only [Function.Embedding.inl_apply]
      ring
    · refine Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.absorb_of_adjoin_eq_top i (Set.range v) hS₀ (Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.baseVarEmbedding σ hN hN') Ew Ew tor.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ tor'.τ A' A'
        hti hAi hAi ψ ψ' hψs hψs' (fun s => by rw [hψ', hEw]; exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_sumMap σ hN hN' E₂ _ _ s) hψ ?_
      rintro _ ⟨a, rfl⟩
      rw [Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.doubleCoord_C_mul_one_add tor'.τ A' (v a) (v a) _ (hAv a), htv a, hAv, Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.subst_C_mul_one_add hψs', hψ', Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_newVariable, map_mul,
        rename_C, map_add, map_one, rename_X]
      simp only [Function.Embedding.inl_apply]
      ring
  · obtain ⟨p, hp, hpp⟩ := Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.forall₂_exists_mem_left hl hpl
    obtain ⟨hq, hτq⟩ := Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.induced_coord_eq hpp
    obtain ⟨⟨φ, hφc, hφ⟩, ⟨ψ, hψc, hψ⟩⟩ := habs p (List.mem_cons_of_mem _ hp)
    have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero fun s => (hφc s).2
    have hψs : HasSubst ψ := hasSubst_of_constantCoeff_zero fun s => (hψc s).2
    obtain ⟨φ', hφ'⟩ : ∃ φ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ → MvPowerSeries ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ ⊕ Fin p'.N) K',
        φ' = Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ (fun w => _root_.MvPowerSeries.rename (Ew.sumMap (finCongr hq).symm.toEmbedding) (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (φ w)))
          (fun a => X (Sum.inl (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a))) := ⟨_, rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ → MvPowerSeries (Fin p'.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor' :: l')).σ) K',
        ψ' = Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst σ hN hN' E₂ (fun w => _root_.MvPowerSeries.rename ((finCongr hq).symm.toEmbedding.sumMap Ew) (Desingularization.SemistableReduction.BallFamilies.mapCoeffs i (ψ w)))
          (fun a => X (Sum.inr (Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.newVariableIndex σ tor' l' hN' a))) := ⟨_, rfl⟩
    have hφc' : ∀ w, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (φ' w) ∧ constantCoeff (φ' w) = 0 := by
      rw [hφ']
      exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_forall σ hN hN' E₂ _ _ (fun F => _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') F ∧ constantCoeff F = 0) (fun w => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_rename_map i _ _ (hφc w)) (fun a => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_X_and_constantCoeff _)
    have hψc' : ∀ w, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (ψ' w) ∧ constantCoeff (ψ' w) = 0 := by
      rw [hψ']
      exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_forall σ hN hN' E₂ _ _ (fun F => _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') F ∧ constantCoeff F = 0) (fun w => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_rename_map i _ _ (hψc w)) (fun a => Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.coeffsIn_bot_X_and_constantCoeff _)
    have hφs' : HasSubst φ' := hasSubst_of_constantCoeff_zero fun s => (hφc' s).2
    have hψs' : HasSubst ψ' := hasSubst_of_constantCoeff_zero fun s => (hψc' s).2
    refine ⟨⟨φ', hφc', ?_⟩, ⟨ψ', hψc', ?_⟩⟩
    · refine Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.absorb_of_adjoin_eq_top i (Set.range v) hS₀ Ew (finCongr hq).symm.toEmbedding Ew (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ p.τ
        (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ A' p'.τ A' hAi hτq hAi φ φ' hφs hφs'
        (fun s => by rw [hφ', hEw]; exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_sumMap σ hN hN' E₂ _ _ s) hφ ?_
      rintro _ ⟨a, rfl⟩
      rw [Desingularization.SemistableReduction.BallFamilies.CubeTorusCommutesLifted.compExpand_of_eq_C A' p'.τ (v a) (hpp.2 a), hAv, Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.subst_C_mul_one_add hφs', hφ', Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_newVariable, map_mul, rename_C,
        map_add, map_one, rename_X]
      rfl
    · refine Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.absorb_of_adjoin_eq_top i (Set.range v) hS₀ (finCongr hq).symm.toEmbedding Ew Ew p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ
        (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (tor :: l)).τ p'.τ A' A' hτq hAi hAi ψ ψ' hψs hψs'
        (fun s => by rw [hψ', hEw]; exact Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_sumMap σ hN hN' E₂ _ _ s) hψ ?_
      rintro _ ⟨a, rfl⟩
      rw [Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.doubleCoord_C_mul_one_add p'.τ A' (v a) (v a) _ (hAv a), hpp.2 a, rename_C, hAv, Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.subst_C_mul_one_add hψs', hψ', Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption.extendedSubst_newVariable]
end

section

theorem forall₂_compose_exists {α β γ δ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → δ → Prop} {T : δ → γ → Prop}
    (H : ∀ a b c, P a b → Q b c → ∃ d, S a d ∧ T d c) :
    ∀ {A : List α} {B : List β} {L' : List γ}, List.Forall₂ P A B → List.Forall₂ Q B L' →
      ∃ L : List δ, List.Forall₂ S A L ∧ List.Forall₂ T L L' := by
  intro A B L' h1 h2
  induction h1 generalizing L' with
  | nil => cases h2; exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hbc hrest =>
      obtain ⟨d, hd1, hd2⟩ := H _ _ _ hab hbc
      obtain ⟨L, hL1, hL2⟩ := ih hrest
      exact ⟨d :: L, List.Forall₂.cons hd1 hL1, List.Forall₂.cons hd2 hL2⟩

end

end Desingularization.SemistableReduction.BallFamilies.ExtensionAbsorption
