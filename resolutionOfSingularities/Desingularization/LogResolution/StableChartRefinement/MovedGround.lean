import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ValuationCharts.Monomials
open IntermediateField Cardinal
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {κ : Subfield Ω} {K L L' : IntermediateField k Ω}

theorem IsSmall.of_cardinal_le (h : IsSmall L) (hc : #L' ≤ max #L ℵ₀) : IsSmall L' :=
  lt_of_le_of_lt (max_le hc (le_max_right _ _)) h
theorem IsSmall.mono (h : IsSmall L) (hle : L' ≤ L) : IsSmall L' :=
  h.of_cardinal_le ((mk_le_of_injective (inclusion hle).injective).trans (le_max_left _ _))
theorem IsSmall.fieldRange (h : IsSmall L) (Q : L →ₐ[k] Ω) : IsSmall Q.fieldRange :=
  h.of_cardinal_le ((mk_le_of_surjective (f := fun x : L => (⟨Q x, x, rfl⟩ : Q.fieldRange))
    (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)).trans (le_max_left _ _))
theorem IsSmall.of_subset_closure (h : IsSmall L) (S : Set Ω) (hS : max #S ℵ₀ < #(IsLocalRing.ResidueField (normValuation Ω).valuationSubring))
    (hle : ∀ x ∈ L', x ∈ Subfield.closure ((L : Set Ω) ∪ S)) : IsSmall L' := by
  have h1 : #L' ≤ #(Subfield.closure ((L : Set Ω) ∪ S)) :=
    mk_le_of_injective (f := fun x => ⟨x.1, hle _ x.2⟩) fun x y h => Subtype.ext (Subtype.mk.inj h)
  have h0 : ℵ₀ < #(IsLocalRing.ResidueField (normValuation Ω).valuationSubring) := (le_max_right _ _).trans_lt h
  refine max_lt ((h1.trans (Subfield.cardinalMk_closure_le_max _)).trans_lt (max_lt ?_ h0)) h0
  exact ((mk_union_le _ _).trans (add_le_max _ _)).trans_lt
    (max_lt (max_lt ((le_max_left _ _).trans_lt h) ((le_max_left _ _).trans_lt hS)) h0)
theorem sup_adjoin_subset_closure (L : IntermediateField k Ω) (S : Set Ω) :
    ∀ x ∈ L ⊔ adjoin k S, x ∈ Subfield.closure ((L : Set Ω) ∪ S) := by
  let F : IntermediateField k Ω := (Subfield.closure ((L : Set Ω) ∪ S)).toIntermediateField fun x =>
    Subfield.subset_closure (Or.inl (L.algebraMap_mem x))
  have hle : L ⊔ adjoin k S ≤ F := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    (adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
  exact fun x hx => hle hx
theorem IsSmall.sup (h : IsSmall L) (h' : IsSmall L') : IsSmall (L ⊔ L') :=
  h.of_subset_closure (L' : Set Ω) h' (by have := sup_adjoin_subset_closure L (L' : Set Ω); rwa [adjoin_self] at this)
theorem IsSmall.sup_adjoin (h : IsSmall L) {S : Set Ω} (hS : S.Finite) : IsSmall (L ⊔ adjoin k S) :=
  h.of_subset_closure S (lt_of_le_of_lt (max_le (hS.lt_aleph0.le.trans (le_max_right _ _)) (le_max_right _ _)) h)
    (sup_adjoin_subset_closure L S)
theorem IsSmall.adjoinTuple (h : IsSmall L) {N : ℕ} (a : Fin N → Ω) : IsSmall (Desingularization.LogResolution.PushedBall.adjoinTuple L a) := h.sup_adjoin (Set.finite_range a)
theorem IsSmall.sup_adjoin_simple (h : IsSmall L) (a : Ω) : IsSmall (L ⊔ k⟮a⟯) := h.sup_adjoin (Set.finite_singleton a)

omit [IsUltrametricDist Ω] in
theorem mem_movedGround {Q : K →ₐ[k] Ω} {z : Ω} : z ∈ movedGround κ Q ↔ ∃ c : K, (c : Ω) ∈ κ ∧ Q c = z := Iff.rfl
omit [IsUltrametricDist Ω] in
theorem movedGround_congr {Q : K →ₐ[k] Ω} {Q' : L →ₐ[k] Ω} (hK : ∀ c ∈ κ, c ∈ K) (hL : ∀ c ∈ κ, c ∈ L)
    (h : ∀ (f : K) (f' : L), (f : Ω) ∈ κ → (f : Ω) = f' → Q' f' = Q f) : movedGround κ Q' = movedGround κ Q := by
  ext z; constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hK _ hc⟩, hc, (h ⟨c, hK _ hc⟩ c hc rfl).symm⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hL _ hc⟩, hc, h c ⟨c, hL _ hc⟩ hc rfl⟩
omit [IsUltrametricDist Ω] in
theorem movedGround_val (hK : ∀ c ∈ κ, c ∈ K) : movedGround κ K.val = κ := by
  ext z; exact ⟨by rintro ⟨c, hc, rfl⟩; exact hc, fun hz => ⟨⟨z, hK z hz⟩, hz, rfl⟩⟩
omit [IsUltrametricDist Ω] in
theorem movedGround_comp (Q : K →ₐ[k] Ω) (Q' : L →ₐ[k] Ω) (Q'' : K →ₐ[k] Ω) (hL : ∀ f, Q f ∈ L)
    (h : ∀ f, Q'' f = Q' ⟨Q f, hL f⟩) : movedGround (movedGround κ Q) Q' = movedGround κ Q'' := by
  ext z; constructor
  · rintro ⟨c, ⟨d, hd, hdc⟩, rfl⟩
    exact ⟨d, hd, (h d).trans (congrArg Q' (Subtype.ext hdc))⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨⟨Q d, hL d⟩, ⟨d, hd, rfl⟩, (h d).symm⟩
omit [IsUltrametricDist Ω] in
theorem movedGround_subset_fieldRange (Q : K →ₐ[k] Ω) : ∀ c ∈ movedGround κ Q, c ∈ Q.fieldRange := by rintro _ ⟨c, -, rfl⟩; exact ⟨c, rfl⟩
omit [IsUltrametricDist Ω] in
theorem finite_frobenius_movedGround (Q : L →ₐ[k] Ω) (hκ : ∀ c ∈ κ, c ∈ L)
    (h : ∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) :
    ∃ _ : ExpChar (movedGround κ Q) (ringExpChar Ω), (frobenius (movedGround κ Q) (ringExpChar Ω)).Finite := by
  obtain ⟨_, hf⟩ := h
  let i : κ →+* L := (κ.subtype).codRestrict L.toSubring fun c => hκ c c.2
  let φ : κ →+* movedGround κ Q := ((Q : L →+* Ω).comp i).codRestrict _ fun c => ⟨i c, c.2, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have hE : ExpChar (movedGround κ Q) (ringExpChar Ω) := expChar_of_injective_ringHom φ.injective _
  refine ⟨hE, RingHom.Finite.of_comp_finite (f := φ) ?_⟩
  have e : (frobenius (movedGround κ Q) (ringExpChar Ω)).comp φ = φ.comp (frobenius κ (ringExpChar Ω)) := by
    ext1 x; simp [frobenius_def]
  rw [e]
  exact (RingHom.Finite.of_surjective φ hφ).comp hf

theorem isAffineModel_map (Q : L →ₐ[k] Ω) {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B)
    (hQ : ∀ f : L, (f : Ω) ∈ B → ‖Q f‖ ≤ 1) : IsAffineModel (movedGround κ Q) (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q) := by
  classical
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => hB.le_toSubalgebra hx
  obtain ⟨S, hSe⟩ := hB.exists_finset_eq_adjoin_union
  have hSubsetB : ∀ x ∈ S, x ∈ B := fun x hx => hSe ▸ Algebra.subset_adjoin (Or.inr hx)
  refine ⟨⟨?_, finite_frobenius_movedGround Q (fun c hc => hBL c (hB.ground_subset c hc)) hB.1.2.1,
    S.attach.image fun x => Q ⟨x.1, hBL _ (hSubsetB _ x.2)⟩, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hB.ground_subset _ hy, rfl⟩
  · let T : Set L := L.val ⁻¹' ((κ : Set Ω) ∪ ↑S)
    have hT : L.val '' T = (κ : Set Ω) ∪ ↑S := Set.image_preimage_eq_of_subset (by
      rintro x hx; exact ⟨⟨x, hBL x (hSe ▸ Algebra.subset_adjoin hx)⟩, rfl⟩)
    have h0 : (B.comap L.val).map L.val = B := by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hBL x hx⟩, hx, rfl⟩⟩
    have h1 : B.comap L.val = Algebra.adjoin k T := by
      apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
      rw [h0, AlgHom.map_adjoin, hT, ← hSe]
    rw [h1, AlgHom.map_adjoin]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
    · rintro (⟨y, hy, rfl⟩ | hz)
      · exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact ⟨_, Or.inr x.2, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact_mod_cast hQ y hy
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 f).1 f.2
    refine ⟨_, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, _, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have : f = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext hf
    rw [this]; exact map_div₀ Q _ _
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩; exact ⟨g / h, map_div₀ Q _ _⟩

theorem IsUniformlyNearId.symm {g : Ω ≃ₐ[k] Ω} (h : IsUniformlyNearId κ g) (hg : ∀ z, ‖g z‖ = ‖z‖) : IsUniformlyNearId κ g.symm := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨ρ, h1, fun c hc => ?_⟩
  rw [← hg, map_sub, g.apply_symm_apply, norm_sub_rev]; exact h2 c hc
theorem IsUniformlyNearId.comp {g g' : Ω ≃ₐ[k] Ω} (h : IsUniformlyNearId κ g) (h' : IsUniformlyNearId κ g') (hg : ∀ z, ‖g z‖ = ‖z‖) :
    IsUniformlyNearId κ (fun z => g (g' z)) := by
  obtain ⟨ρ, h1, h2⟩ := h; obtain ⟨ρ', h1', h2'⟩ := h'
  refine ⟨max ρ ρ', max_lt h1 h1', fun c hc => ?_⟩
  have : g (g' c) - c = g (g' c - c) + (g c - c) := by rw [map_sub]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hg _).le.trans ((h2' c hc).trans (le_max_right _ _))) ((h2 c hc).trans (le_max_left _ _)))
omit [IsUltrametricDist Ω] in
theorem IsUniformlyNearId.congr {g g' : Ω → Ω} (h : IsUniformlyNearId κ g) (e : ∀ c ∈ κ, g' c = g c) : IsUniformlyNearId κ g' := by
  obtain ⟨ρ, h1, h2⟩ := h; exact ⟨ρ, h1, fun c hc => by rw [e c hc]; exact h2 c hc⟩
omit [IsUltrametricDist Ω] in
theorem isUniformlyNearId_of_forall_eq {g : Ω → Ω} (e : ∀ c ∈ κ, g c = c) : IsUniformlyNearId κ g :=
  ⟨0, one_pos, fun c hc => by rw [e c hc, sub_self, norm_zero]⟩
theorem AutomorphismFamily.isUniformlyNearId_toAlgEquiv {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κ K a) : IsUniformlyNearId κ Φ.g := Φ.linked
theorem AutomorphismFamily.isUniformlyNearId_toAlgEquiv_symm {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κ K a) : IsUniformlyNearId κ Φ.g.symm := Φ.isUniformlyNearId_toAlgEquiv.symm Φ.iso

theorem IsSmallFiniteTypeOverGround.mem_of_mem_ground (h : IsSmallFiniteTypeOverGround κ K) : ∀ c ∈ κ, c ∈ K := fun c hc => h.1.choose_spec.le_toSubalgebra (h.1.choose_spec.ground_subset c hc)
theorem IsSmallFiniteTypeOverGround.norm_le_one (h : IsSmallFiniteTypeOverGround κ K) : ∀ c ∈ κ, ‖c‖ ≤ 1 := fun c hc => by
  exact_mod_cast h.1.choose_spec.2.1 c (h.1.choose_spec.ground_subset c hc)
theorem mem_centerRing_of_isCenterOfFiniteType {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) : ∀ c ∈ κ, c ∈ C.R := fun c hc => by
  obtain ⟨B, hB, hR⟩ := h
  rw [← SetLike.mem_coe, hR]; exact le_centerSubalgebra (w := normValuation Ω) B (hB.ground_subset c hc)
theorem exists_isAffineModel_of_adjoin (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h1 : ∀ c ∈ κ, c ∈ K) (h2 : ∀ c ∈ κ, ‖c‖ ≤ 1)
    (h3 : ∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) (S : Finset Ω) (hS : ∀ z ∈ S, z ∈ K)
    (h4 : ∀ f ∈ K, f ∈ adjoin k ((κ : Set Ω) ∪ ↑S)) : ∃ A, IsAffineModel κ (normValuation Ω) K A := by
  classical
  have hw' : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => NNReal.eq (by simpa using hw c hc)
  let T : Finset Ω := S.image fun z => if ‖z‖ ≤ 1 then z else z⁻¹
  have hK : K = adjoin k ((κ : Set Ω) ∪ ↑T) := by
    refine le_antisymm (fun f hf => adjoin_le_iff.2 ?_ (h4 f hf)) (adjoin_le_iff.2 ?_)
    · rintro z (hz | hz)
      · exact subset_adjoin _ _ (Or.inl hz)
      · have : (if ‖z‖ ≤ 1 then z else z⁻¹) ∈ adjoin k ((κ : Set Ω) ∪ ↑T) :=
          subset_adjoin _ _ (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
        split_ifs at this
        · exact this
        · simpa using inv_mem this
    · rintro z (hz | hz)
      · exact h1 z hz
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        split_ifs
        · exact hS y hy
        · exact K.inv_mem (hS y hy)
  have hT : ∀ z ∈ T, normValuation Ω z ≤ 1 := fun z hz => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    split_ifs with h
    · exact_mod_cast h
    · have : ‖y⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact_mod_cast this
  obtain ⟨A, hA, -⟩ := exists_isAffineModel (κg := κ) hw' K h1 (fun c hc => by exact_mod_cast h2 c hc) h3 ⟨T, fun z hz => ⟨hK ▸ subset_adjoin _ _ (Or.inr hz), hT z hz⟩,
    fun f => by rw [hK]; exact mem_adjoin_iff_div⟩ ∅ (by simp)
  exact ⟨A, hA⟩
theorem exists_finset_adjoin_of_isAffineModel {A : Subalgebra k Ω} (hA : IsAffineModel κ (normValuation Ω) K A) :
    ∃ S : Finset Ω, (∀ z ∈ S, z ∈ K) ∧ ∀ f ∈ K, f ∈ adjoin k ((κ : Set Ω) ∪ ↑S) := by
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  refine ⟨S, fun z hz => hA.le_toSubalgebra (hS ▸ Algebra.subset_adjoin (Or.inr hz)), fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
  exact div_mem (algebra_adjoin_le_adjoin k _ (hS ▸ hg)) (algebra_adjoin_le_adjoin k _ (hS ▸ hh))
theorem IsSmallFiniteTypeOverGround.sup_adjoin (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : IsSmallFiniteTypeOverGround κ K) {Z : Set Ω} (hZ : Z.Finite) :
    IsSmallFiniteTypeOverGround κ (K ⊔ adjoin k Z) := by
  classical
  obtain ⟨S, h1, h2⟩ := exists_finset_adjoin_of_isAffineModel h.1.choose_spec
  refine ⟨exists_isAffineModel_of_adjoin hw (fun c hc => (le_sup_left : K ≤ _) (h.mem_of_mem_ground c hc)) h.norm_le_one h.1.choose_spec.1.2.1 (S ∪ hZ.toFinset)
    (fun z hz => ?_) (fun f hf => (sup_le (fun x hx => ?_) (adjoin.mono _ _ _ fun x hx => ?_) : K ⊔ adjoin k Z ≤ _) hf),
    h.2.sup_adjoin hZ⟩
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact (le_sup_left : K ≤ _) (h1 z hz)
    · exact (le_sup_right : adjoin k Z ≤ _) (subset_adjoin _ _ (hZ.mem_toFinset.1 hz))
  · exact adjoin.mono _ _ _ (Set.union_subset_union_right _ (by simp)) (h2 x hx)
  · exact Or.inr (by simp [hx])
theorem IsSmallFiniteTypeOverGround.adjoinTuple (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : IsSmallFiniteTypeOverGround κ K) {N : ℕ} (a : Fin N → Ω) :
    IsSmallFiniteTypeOverGround κ (Desingularization.LogResolution.PushedBall.adjoinTuple K a) := h.sup_adjoin hw (Set.finite_range a)
theorem IsValuedFunctionFieldOverGround.sup_adjoin (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : IsValuedFunctionFieldOverGround κ K) {Z : Set Ω} (hZ : Z.Finite) :
    IsValuedFunctionFieldOverGround κ (K ⊔ adjoin k Z) :=
  ⟨h.1.sup_adjoin hw hZ, h.2.imp fun _ hx => ⟨(le_sup_left : K ≤ _) hx.1, hx.2⟩⟩
theorem IsValuedFunctionFieldOverGround.adjoinTuple (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : IsValuedFunctionFieldOverGround κ K) {N : ℕ} (a : Fin N → Ω) :
    IsValuedFunctionFieldOverGround κ (Desingularization.LogResolution.PushedBall.adjoinTuple K a) := h.sup_adjoin hw (Set.finite_range a)
theorem IsSmallFiniteTypeOverGround.fieldRange (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : IsSmallFiniteTypeOverGround κ K) (Q : K →ₐ[k] Ω)
    (hQ : ∀ c : K, (c : Ω) ∈ κ → ‖Q c‖ ≤ 1) : IsSmallFiniteTypeOverGround (movedGround κ Q) Q.fieldRange := by
  classical
  obtain ⟨S, h1, h2⟩ := exists_finset_adjoin_of_isAffineModel h.1.choose_spec
  refine ⟨exists_isAffineModel_of_adjoin hw (movedGround_subset_fieldRange Q) (by rintro _ ⟨c, hc, rfl⟩; exact hQ c hc) (finite_frobenius_movedGround Q h.mem_of_mem_ground h.1.choose_spec.1.2.1)
    (S.attach.image fun x => Q ⟨x.1, h1 _ x.2⟩) (fun z hz => ?_) ?_, h.2.fieldRange Q⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨_, rfl⟩
  · rintro _ ⟨f, rfl⟩
    have key : ∀ x ∈ adjoin k ((κ : Set Ω) ∪ ↑S), ∃ hx : x ∈ K, Q ⟨x, hx⟩ ∈
        adjoin k ((movedGround κ Q : Set Ω) ∪ ↑(S.attach.image fun x => Q ⟨x.1, h1 _ x.2⟩)) := fun x hx => by
      induction hx using adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact ⟨h.mem_of_mem_ground x hx, subset_adjoin _ _ (Or.inl ⟨_, hx, rfl⟩)⟩
        · exact ⟨h1 x hx, subset_adjoin _ _ (Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)))⟩
      | algebraMap c => exact ⟨K.algebraMap_mem c, by
          rw [show (⟨algebraMap k Ω c, K.algebraMap_mem c⟩ : K) = algebraMap k K c from rfl, AlgHom.commutes]
          exact IntermediateField.algebraMap_mem _ c⟩
      | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by
          rw [show (⟨x + y, _⟩ : K) = ⟨x, hx.1⟩ + ⟨y, hy.1⟩ from rfl, map_add]; exact add_mem hx.2 hy.2⟩
      | inv x _ hx => exact ⟨K.inv_mem hx.1, by
          rw [show (⟨x⁻¹, _⟩ : K) = (⟨x, hx.1⟩ : K)⁻¹ from rfl, map_inv₀]; exact inv_mem hx.2⟩
      | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by
          rw [show (⟨x * y, _⟩ : K) = ⟨x, hx.1⟩ * ⟨y, hy.1⟩ from rfl, map_mul]; exact mul_mem hx.2 hy.2⟩
    exact (key f (h2 f f.2)).2
end Desingularization.LogResolution.PushedBall
