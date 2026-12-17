import Foliation.AllRanks.Global.Assembly.TangentSGSplitAtBoundary
import Foliation.AllRanks.Global.Assembly.LocalizationOffBoundary
import Foliation.AllRanks.Global.Assembly.TangentTransferFromStalk

open Foliation.Statement.RationalCharts Foliation.Statement Foliation.AllRanks.Local.GoodLocus

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

section Emb

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_ne_zero_of_primeCompl (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] (y : Q.primeCompl) :
    ((y : S) : E) ≠ 0 := by
  intro h
  apply y.2
  have : (y : S) = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact Q.zero_mem

noncomputable def localizationEmbedding (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] : Localization.AtPrime Q →ₐ[k] E :=
  IsLocalization.liftAlgHom (M := Q.primeCompl) (S := Localization.AtPrime Q) (f := S.val)
    (fun y => IsUnit.mk0 _ (coe_ne_zero_of_primeCompl S Q y))

theorem localizationEmbedding_algebraMap (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] (a : S) :
    localizationEmbedding S Q (algebraMap S (Localization.AtPrime Q) a) = (a : E) := by
  simp [localizationEmbedding, IsLocalization.lift_eq]

theorem localizationEmbedding_mk' (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] (a : S) (t : Q.primeCompl) :
    localizationEmbedding S Q (IsLocalization.mk' (Localization.AtPrime Q) a t) = (a : E) / ((t : S) : E) := by
  have ht := coe_ne_zero_of_primeCompl S Q t
  simp only [localizationEmbedding, IsLocalization.coe_liftAlgHom]
  rw [IsLocalization.lift_mk'_spec]
  show (a : E) = ((t : S) : E) * ((a : E) / ((t : S) : E))
  field_simp

theorem localizationEmbedding_injective (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] : Function.Injective (localizationEmbedding S Q) := by
  intro y z h
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
  rw [localizationEmbedding_mk', localizationEmbedding_mk'] at h
  have hs := coe_ne_zero_of_primeCompl S Q s
  have ht := coe_ne_zero_of_primeCompl S Q t
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  apply Subtype.ext
  push_cast
  rw [div_eq_div_iff hs ht] at h
  linear_combination h

theorem localizationEmbedding_range (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] :
    (((localizationEmbedding S Q).range : Subalgebra k E) : Set E) = ((localizationAt S Q : Subalgebra k E) : Set E) := by
  rw [coe_localizationAt_subalgebra_eq_locSet]
  ext z
  simp only [SetLike.mem_coe, AlgHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
    exact ⟨a, s, s.2, (localizationEmbedding_mk' S Q a s)⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.AtPrime Q) a (⟨b, hb⟩ : Q.primeCompl), localizationEmbedding_mk' S Q a _⟩

theorem localizationEmbedding_derivation_eq (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime]
    (δ : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q)) (θ : Derivation k E E)
    (h : ∀ s : S, θ (s : E) = localizationEmbedding S Q (δ (algebraMap S _ s))) (y : Localization.AtPrime Q) :
    θ (localizationEmbedding S Q y) = localizationEmbedding S Q (δ y) := by
  obtain ⟨⟨a, t⟩, hy⟩ := IsLocalization.surj Q.primeCompl y
  have ht := coe_ne_zero_of_primeCompl S Q t
  have hy : y * algebraMap S (Localization.AtPrime Q) (t : S) = algebraMap S (Localization.AtPrime Q) a := hy
  have hey : localizationEmbedding S Q y * ((t : S) : E) = (a : E) := by
    have := congrArg (localizationEmbedding S Q) hy
    rwa [map_mul, localizationEmbedding_algebraMap, localizationEmbedding_algebraMap] at this
  have h1 : localizationEmbedding S Q y * θ ((t : S) : E) + ((t : S) : E) * localizationEmbedding S Q (δ y) = θ (a : E) := by
    have := congrArg (fun z => localizationEmbedding S Q (δ z)) hy
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, localizationEmbedding_algebraMap] at this
    rw [h, h]
    linear_combination this
  have h2 : localizationEmbedding S Q y * θ ((t : S) : E) + ((t : S) : E) * θ (localizationEmbedding S Q y) = θ (a : E) := by
    have := θ.leibniz (localizationEmbedding S Q y) ((t : S) : E)
    rw [hey] at this
    simp only [smul_eq_mul] at this
    linear_combination -this
  have h3 : ((t : S) : E) * (θ (localizationEmbedding S Q y) - localizationEmbedding S Q (δ y)) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 ht
  · exact sub_eq_zero.1 h4

end Emb

section TT

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_restrict_of_mem_localizeDerivationModule (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (S : Subalgebra k E)
    {ι : Type*} (x : ι → S) (Q : Ideal S) [Q.IsPrime]
    (δ : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q)) (hδ : δ ∈ localizeDerivationModule (logFoliationOn K F S x) Q) :
    ∃ θ ∈ extendedFoliation K F, ∀ y, θ (localizationEmbedding S Q y) = localizationEmbedding S Q (δ y) := by
  unfold localizeDerivationModule at hδ
  induction hδ using Submodule.span_induction with
  | mem δ hδ =>
    obtain ⟨V, hV, hVδ⟩ := hδ
    obtain ⟨θ, hθ, hθV⟩ := (Submodule.mem_inf.1 hV).2
    refine ⟨θ, hθ, localizationEmbedding_derivation_eq S Q δ θ (fun s => ?_)⟩
    rw [hVδ, localizationEmbedding_algebraMap]
    exact hθV s
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add δ η _ _ h1 h2 =>
    obtain ⟨θ, hθ, h⟩ := h1
    obtain ⟨θ', hθ', h'⟩ := h2
    exact ⟨θ + θ', Submodule.add_mem _ hθ hθ', fun y => by simp [h, h']⟩
  | smul c δ _ h =>
    obtain ⟨θ, hθ, h⟩ := h
    exact ⟨localizationEmbedding S Q c • θ, Submodule.smul_mem _ _ hθ, fun y => by simp [h]⟩

theorem exists_derivation_clear_denominators (S : Subalgebra k E) (Q : Ideal S) [Q.IsPrime] (θ : Derivation k E E)
    (hθ : ∀ s : S, ∃ a : S, ∃ t : Q.primeCompl, ((t : S) : E) * θ (s : E) = (a : E)) (G : Finset E)
    (hG : ∀ g ∈ G, g ∈ S) :
    ∃ t : Q.primeCompl, ∀ g ∈ G, ((t : S) : E) * θ g ∈ S := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, fun g hg => by simp at hg⟩
  | insert g G hgG ih =>
    obtain ⟨t', ht'⟩ := ih (fun g' hg' => hG g' (Finset.mem_insert_of_mem hg'))
    obtain ⟨a, t, hat⟩ := hθ ⟨g, hG g (Finset.mem_insert_self g G)⟩
    have hat : ((t : S) : E) * θ g = (a : E) := hat
    refine ⟨t' * t, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · have : (((t' * t : Q.primeCompl) : S) : E) * θ g' = (t' : S) * (a : E) := by
        rw [← hat]; push_cast; ring
      rw [this]
      exact S.mul_mem (t' : S).2 a.2
    · have : (((t' * t : Q.primeCompl) : S) : E) * θ g' = (t : S) * (((t' : S) : E) * θ g') := by
        push_cast; ring
      rw [this]
      exact S.mul_mem (t : S).2 (ht' g' hg')

theorem mem_localizeDerivationModule_of_restrict (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (S : Subalgebra k E)
    (hS : S.FG) {r : ℕ} (x : Fin r → S) (Q : Ideal S) [Q.IsPrime] (hx : ∀ l, x l ∉ Q)
    (δ : Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q)) (θ : Derivation k E E)
    (hθ : θ ∈ extendedFoliation K F) (h : ∀ y, θ (localizationEmbedding S Q y) = localizationEmbedding S Q (δ y)) : δ ∈ localizeDerivationModule (logFoliationOn K F S x) Q := by
  classical
  obtain ⟨G, hG⟩ := hS
  have hGS : ∀ g ∈ G, g ∈ S := fun g hg => hG ▸ Algebra.subset_adjoin (Finset.mem_coe.2 hg)
  have hden : ∀ s : S, ∃ a : S, ∃ t : Q.primeCompl, ((t : S) : E) * θ (s : E) = (a : E) := by
    intro s
    obtain ⟨⟨a, t⟩, hy⟩ := IsLocalization.surj Q.primeCompl (δ (algebraMap S (Localization.AtPrime Q) s))
    refine ⟨a, t, ?_⟩
    have hy : δ (algebraMap S (Localization.AtPrime Q) s) * algebraMap S (Localization.AtPrime Q) (t : S) =
      algebraMap S (Localization.AtPrime Q) a := hy
    have := congrArg (localizationEmbedding S Q) hy
    rw [map_mul, localizationEmbedding_algebraMap, localizationEmbedding_algebraMap, ← h, localizationEmbedding_algebraMap] at this
    linear_combination this
  obtain ⟨t0, ht0⟩ := exists_derivation_clear_denominators S Q θ hden G hGS
  have key : ∀ z ∈ Algebra.adjoin k (G : Set E), ((t0 : S) : E) * θ z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem g hg => exact ht0 g hg
    | algebraMap c => rw [Derivation.map_algebraMap, mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact S.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have haS : a ∈ S := hG ▸ ha'
      have hbS : b ∈ S := hG ▸ hb'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show ((t0 : S) : E) * (a * θ b + b * θ a) = a * (((t0 : S) : E) * θ b) + b * (((t0 : S) : E) * θ a) by ring]
      exact S.add_mem (S.mul_mem haS hb) (S.mul_mem hbS ha)
  have ht0S : ∀ s : S, ((t0 : S) : E) * θ (s : E) ∈ S := fun s => key s (hG.symm ▸ s.2)
  let t : S := (t0 : S) * ∏ l, x l
  have htQ : t ∈ Q.primeCompl :=
    Q.primeCompl.mul_mem t0.2 (prod_mem fun l _ => hx l)
  have htE : (t : E) = ((t0 : S) : E) * ∏ l, ((x l : S) : E) := by
    simp [t]
  have hW : ∀ s : S, (t : E) * θ (s : E) ∈ S := by
    intro s
    rw [htE, show ((t0 : S) : E) * (∏ l, ((x l : S) : E)) * θ (s : E) =
      (∏ l, ((x l : S) : E)) * (((t0 : S) : E) * θ (s : E)) by ring]
    exact S.mul_mem (by exact_mod_cast (∏ l, x l).2) (ht0S s)
  let Wl : S →ₗ[k] S :=
    { toFun := fun s => ⟨(t : E) * θ (s : E), hW s⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun c a => Subtype.ext (by simp) }
  let W : Derivation k S S := Derivation.mk' Wl (fun a b => Subtype.ext (by
    simp only [Wl, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul,
      Subalgebra.coe_add]
    ring))
  have hWapp : ∀ s : S, ((W s : S) : E) = (t : E) * θ (s : E) := fun s => rfl
  have hWTT : W ∈ logFoliationOn K F S x := by
    refine Submodule.mem_inf.2 ⟨fun l => ?_, ⟨(t : E) • θ, Submodule.smul_mem _ _ hθ, fun s => ?_⟩⟩
    · rw [Ideal.mem_span_singleton']
      have hmem : ((t0 : S) : E) * (∏ l' ∈ Finset.univ.erase l, ((x l' : S) : E)) * θ ((x l : S) : E) ∈ S := by
        rw [show ((t0 : S) : E) * (∏ l' ∈ Finset.univ.erase l, ((x l' : S) : E)) * θ ((x l : S) : E) =
          (∏ l' ∈ Finset.univ.erase l, ((x l' : S) : E)) * (((t0 : S) : E) * θ ((x l : S) : E)) by ring]
        exact S.mul_mem (by exact_mod_cast (∏ l' ∈ Finset.univ.erase l, x l').2) (ht0S _)
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      show ((t0 : S) : E) * (∏ l' ∈ Finset.univ.erase l, ((x l' : S) : E)) * θ ((x l : S) : E) * ((x l : S) : E) =
        ((W (x l) : S) : E)
      rw [hWapp, htE, ← Finset.prod_erase_mul Finset.univ (fun l' => ((x l' : S) : E))
        (Finset.mem_univ l)]
      ring
    · rw [Derivation.smul_apply, smul_eq_mul, hWapp]
  have hgen : algebraMap S (Localization.AtPrime Q) t • δ ∈ localizeDerivationModule (logFoliationOn K F S x) Q := by
    unfold localizeDerivationModule
    refine Submodule.subset_span ⟨W, hWTT, fun b => localizationEmbedding_injective S Q ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, localizationEmbedding_algebraMap, ← h, localizationEmbedding_algebraMap, localizationEmbedding_algebraMap,
      hWapp]
  have hu : IsUnit (algebraMap S (Localization.AtPrime Q) t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q t).2 htQ
  obtain ⟨u, hu⟩ := hu
  have hδ : δ = ((u⁻¹ : (Localization.AtPrime Q)ˣ) : Localization.AtPrime Q) •
      (algebraMap S (Localization.AtPrime Q) t • δ) := by
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [hδ]
  exact Submodule.smul_mem _ _ hgen

end TT

theorem comap_inclusion_isMaximal_of_fg {k E : Type u} [Field k] [Field E] [Algebra k E] (D Bq : Subalgebra k E) (hDB : D ≤ Bq)
    (hB : Bq.FG) (p : Ideal Bq) [hp : p.IsMaximal] : (p.comap (Subalgebra.inclusion hDB)).IsMaximal := by
  haveI : Algebra.FiniteType k Bq := (Subalgebra.fg_iff_finiteType Bq).1 hB
  letI := Ideal.Quotient.field p
  haveI : Module.Finite k (Bq ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (Bq ⧸ p)
  let g : D ⧸ p.comap (Subalgebra.inclusion hDB) →ₐ[k] Bq ⧸ p :=
    Ideal.quotientMapₐ p (Subalgebra.inclusion hDB) le_rfl
  have hg : Function.Injective g := fun a b h =>
    Ideal.quotientMap_injective' (f := ((Subalgebra.inclusion hDB : D →ₐ[k] Bq) : D →+* Bq)) (H := le_rfl) le_rfl h
  haveI : Algebra.IsIntegral k (D ⧸ p.comap (Subalgebra.inclusion hDB)) := Algebra.IsIntegral.of_injective g hg
  haveI : (p.comap (Subalgebra.inclusion hDB)).IsPrime := Ideal.comap_isPrime _ p
  exact Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField k))

theorem tangentModuleStronglyGoodOffBoundary : TangentModuleStronglyGoodOffBoundary.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H hPL hsp hB p _ hpf
  obtain ⟨Pr, hPr, hfPr, hiff, hloc⟩ := localizationAt_eq_localization_offBoundary R P k E K F L D hD f Bq r x H p hpf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hSGD, hDB, hBfg, -, -, hfx, -⟩ := H
  haveI := hPr
  have hPreq : Pr = p.comap (Subalgebra.inclusion hDB) := by
    ext d
    rw [hiff d, Ideal.mem_comap]
    constructor
    · rintro ⟨b, hb, he⟩
      have : Subalgebra.inclusion hDB d = b := Subtype.ext he.symm
      rw [this]; exact hb
    · intro h; exact ⟨_, h, rfl⟩
  haveI hPrm : Pr.IsMaximal := hPreq ▸ comap_inclusion_isMaximal_of_fg D Bq hDB hBfg p
  have hSG := hSGD Pr hfPr
  have hx : ∀ l, x l ∉ p := fun l hl => hpf ((hfx p inferInstance).2 ⟨l, hl⟩)
  have hrange : (localizationEmbedding D Pr).range = (localizationEmbedding Bq p).range := by
    apply SetLike.coe_injective
    rw [localizationEmbedding_range, localizationEmbedding_range, hloc]
  let φ : Localization.AtPrime Pr ≃ₐ[k] Localization.AtPrime p :=
    ((AlgEquiv.ofInjective (localizationEmbedding D Pr) (localizationEmbedding_injective D Pr)).trans (Subalgebra.equivOfEq _ _ hrange)).trans
      (AlgEquiv.ofInjective (localizationEmbedding Bq p) (localizationEmbedding_injective Bq p)).symm
  have hφ : ∀ y, localizationEmbedding Bq p (φ y) = localizationEmbedding D Pr y := by
    intro y
    have := congrArg Subtype.val ((AlgEquiv.ofInjective (localizationEmbedding Bq p) (localizationEmbedding_injective Bq p)).apply_symm_apply
      ((Subalgebra.equivOfEq _ _ hrange) (AlgEquiv.ofInjective (localizationEmbedding D Pr) (localizationEmbedding_injective D Pr) y)))
    exact this
  have hφ' : ∀ w, localizationEmbedding D Pr (φ.symm w) = localizationEmbedding Bq p w := by
    intro w
    rw [← hφ, AlgEquiv.apply_symm_apply]
  refine isStronglyGood_of_conjDerivation φ (fun δ hδ => ?_) (fun δ' hδ' => ?_) hSG
  · obtain ⟨θ, hθ, hθδ⟩ := exists_restrict_of_mem_localizeDerivationModule K F D (Fin.elim0 : Fin 0 → D) Pr δ hδ
    refine mem_localizeDerivationModule_of_restrict K F Bq hBfg x p hx _ θ hθ (fun y' => ?_)
    rw [conjDerivation_apply, hφ, ← hθδ, hφ']
  · obtain ⟨θ, hθ, hθδ⟩ := exists_restrict_of_mem_localizeDerivationModule K F Bq x p δ' hδ'
    refine mem_localizeDerivationModule_of_restrict K F D hD (Fin.elim0 : Fin 0 → D) Pr (fun l => Fin.elim0 l) _ θ hθ (fun y => ?_)
    rw [conjDerivation_apply, AlgEquiv.symm_symm, hφ', ← hθδ, hφ]

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem tangentModuleStronglyGoodOffBoundary_holds : TangentModuleStronglyGoodOffBoundary.{u} := tangentModuleStronglyGoodOffBoundary

end Foliation.AllRanks.Global.Assembly
