import Desingularization.SemistableReduction.PushedTowers.GaussBaseField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace LaterGaussExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem mem_of_isAffineModel {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) K A) {x : Ω} (hx : x ∈ A) : x ∈ K :=
  (hA.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩

theorem adjoinTuple_adjoinTuple_parameter_eq_sup (Y : PushedValuation X) {m : ℕ} (b : Fin m → Ω) :
    adjoinTuple (adjoinTuple K ![Y.u]) b = K ⊔ IntermediateField.adjoin k (insert Y.u (Set.range b)) := by
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) ?_
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact (le_sup_right : IntermediateField.adjoin k (insert Y.u (Set.range b)) ≤ _)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      exact (le_sup_right : IntermediateField.adjoin k (insert Y.u (Set.range b)) ≤ _)
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  · refine sup_le ((le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b)) ?_
    rw [adjoin_le_iff]; rintro z (rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) (parameter_mem_adjoinTuple Y)
    · exact mem_adjoinTuple _ b i

theorem map_comap_val_of_forall_mem {L : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : ∀ x ∈ B, x ∈ L) :
    (B.comap L.val).map L.val = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

theorem isAffineModel_map_extension [CompleteSpace Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X)
    {b : Fin nA → Ω} (hb1 : ∀ i, ‖b i‖ ≤ 1) (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (A : Subalgebra k Ω) (hA : IsAffineModel (normValuation Ω) K A) (hAR : (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A) :
    IsAffineModel (normValuation Ω) (adjoinTuple Y.Q.fieldRange b)
      (((A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb) := by
  classical
  set s : Finset Ω := insert Y.u (Finset.univ.image b) with hsdef
  have hs : (s : Set Ω) = insert Y.u (Set.range b) := by simp [s]
  have hu1 : ‖Y.u‖ ≤ 1 := by
    have h := (MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1
    have h2 : ‖Y.u‖₊ ≤ 1 := h ▸ Y.ru_lt.le
    exact_mod_cast h2
  have hs1 : ∀ z ∈ s, normValuation Ω z ≤ 1 := by
    intro z hz
    rw [← Finset.mem_coe, hs] at hz
    show ‖z‖₊ ≤ 1
    rcases hz with rfl | ⟨i, rfl⟩
    · exact_mod_cast hu1
    · exact_mod_cast hb1 i
  have hB₀ := hA.sup_adjoin hw s hs1
  rw [hs] at hB₀
  rw [← adjoinTuple_adjoinTuple_parameter_eq_sup Y b] at hB₀
  have hBL : ∀ x ∈ (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))), x ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := fun x hx => (hB₀.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ h : x ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b), ‖Qb ⟨x, h⟩‖ ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).mul_mem hx hy, ?_⟩
        show ‖Qb (⟨x, hx⟩ * ⟨y, hy⟩)‖ ≤ 1
        rw [map_mul, norm_mul]; exact mul_le_one₀ nx (norm_nonneg _) ny
      add_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).add_mem hx hy, ?_⟩
        show ‖Qb (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nx ny)
      algebraMap_mem' := fun c => by
        refine ⟨(adjoinTuple (adjoinTuple K ![Y.u]) b).algebraMap_mem c, ?_⟩
        show ‖Qb (algebraMap k (adjoinTuple (adjoinTuple K ![Y.u]) b) c)‖ ≤ 1
        rw [AlgHom.commutes]
        by_cases hc : c = 0
        · simp [hc]
        · have := hw c hc
          have h2 : ‖algebraMap k Ω c‖₊ = 1 := this
          have h3 : ‖algebraMap k Ω c‖ = 1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
          exact h3.le }
  have hBT : (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by rw [← SetLike.mem_coe, hAR]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_isAffineModel hA hx
      refine ⟨hBL x ((le_sup_left : A ≤ (A ⊔ Algebra.adjoin k (insert Y.u (Set.range b)))) hx), ?_⟩
      rw [hQ (IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) ⟨x, hxK⟩) _ rfl]
      exact norm_restrictToBase_le_one Y ⟨x, hxK⟩ (MonomialElements.firstChart_localRing_le_thirdChart_localRing X hxR)
    · rintro z (rfl | ⟨i, rfl⟩)
      · refine ⟨(le_sup_left : adjoinTuple K ![Y.u] ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b)) (parameter_mem_adjoinTuple Y), ?_⟩
        rw [hQ ⟨Y.u, parameter_mem_adjoinTuple Y⟩ _ rfl, Y.Q_u ⟨Y.u, parameter_mem_adjoinTuple Y⟩ rfl]
        exact hu1
      · refine ⟨mem_adjoinTuple _ b i, ?_⟩
        rw [hQb i _ rfl]; exact hb1 i
  rw [← fieldRange_extension_eq_adjoinTuple Y Qb hQ hQb]
  refine ⟨Subalgebra.FG.map _ (Subalgebra.fg_of_fg_map _ (adjoinTuple (adjoinTuple K ![Y.u]) b).val Subtype.val_injective (by
      rw [map_comap_val_of_forall_mem hBL]; exact hB₀.1)), ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyL, hny⟩ := hBT hy
    change ‖Qb y‖₊ ≤ 1
    have : ‖Qb y‖ ≤ 1 := hny
    exact_mod_cast this
  · intro hz
    obtain ⟨z, hzf⟩ := AlgHom.mem_fieldRange.1 hz
    obtain ⟨g, hg, h, hh, hze⟩ := (hB₀.2.2 z).1 z.2
    refine ⟨Qb ⟨g, hBL g hg⟩, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, Qb ⟨h, hBL h hh⟩, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have hze' : z = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext (by rw [hze]; rfl)
    rw [← hzf, hze', map_div₀]
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩
    exact div_mem (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩) (AlgHom.mem_fieldRange.2 ⟨h, rfl⟩)

end LaterGaussExtension
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
