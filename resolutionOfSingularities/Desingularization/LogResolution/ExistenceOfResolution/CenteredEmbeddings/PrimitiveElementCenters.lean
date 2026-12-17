import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.PrimitiveElementCenters
section
section

open Polynomial IntermediateField

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt {S L C K : Type*} [CommRing S] [Field L] [Field C] [Field K] [Algebra S L]
    [Algebra K L] [Algebra K C] (V : ValuationSubring C) (q : Ideal S) (ε : L →ₐ[K] C) : Prop :=
  ∀ s : S, V.valuation (ε (algebraMap S L s)) < 1 ↔ s ∈ q

variable {O S K L C : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
  [CommRing S] [IsDomain S] [Field K] [Field L] [Field C] [IsAlgClosed C]
  [Algebra O S] [Algebra.IsIntegral O S] [Algebra O K] [IsFractionRing O K] [Algebra S L]
  [IsFractionRing S L] [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O S L]
  [Algebra K C]

omit [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O] [IsDomain S] [IsAlgClosed C]
  [Algebra.IsIntegral O S] [IsFractionRing O K] [IsFractionRing S L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.embedding_algebraMap (ε : L →ₐ[K] C) (x : O) :
    ε (algebraMap O L x) = algebraMap K C (algebraMap O K x) := by
  rw [IsScalarTower.algebraMap_apply O K L, ε.commutes]

omit [IsLocalRing O] [IsIntegrallyClosed O] [IsDomain S] [IsAlgClosed C] [IsFractionRing O K]
  [IsFractionRing S L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.valuation_embedding_le_one (V : ValuationSubring C) (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (ε : L →ₐ[K] C) (s : S) : V.valuation (ε (algebraMap S L s)) ≤ 1 := by
  have hv : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun x => V.valuation_le_one x,
      fun x h => ⟨⟨x, (V.valuation_le_one_iff x).mp h⟩, rfl⟩⟩
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := O) s
  let ψ : O →+* V := ((algebraMap K C).comp (algebraMap O K)).codRestrict V hV
  have hψ : (algebraMap V C).comp ψ = (ε : L →+* C).comp (algebraMap O L) := by
    ext x; simp [ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.embedding_algebraMap]
  have hint : IsIntegral V (ε (algebraMap S L s)) := by
    refine ⟨p.map ψ, hpm.map ψ, ?_⟩
    rw [eval₂_map, hψ]
    have h1 := Polynomial.hom_eval₂ p (algebraMap O S) (algebraMap S L) s
    rw [hp, map_zero, ← IsScalarTower.algebraMap_eq] at h1
    have h2 := Polynomial.hom_eval₂ p (algebraMap O L) (ε : L →+* C) (algebraMap S L s)
    rw [← h1, map_zero] at h2
    exact h2.symm
  exact hv.mem_of_integral hint

omit [IsLocalRing O] [IsIntegrallyClosed O] [IsDomain S] [IsAlgClosed C] [IsFractionRing O K]
  [IsFractionRing S L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isPrime_center (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V) (ε : L →ₐ[K] C) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s : S, s ∈ Q ↔ V.valuation (ε (algebraMap S L s)) < 1 := by
  let ψ : S →+* V := ((ε : L →+* C).comp (algebraMap S L)).codRestrict V
    (fun s => (V.valuation_le_one_iff _).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.valuation_embedding_le_one V hV ε s))
  refine ⟨(IsLocalRing.maximalIdeal V).comap ψ, Ideal.comap_isPrime _ _, fun s => ?_⟩
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

omit [IsIntegrallyClosed O] [IsDomain S] [IsAlgClosed C] [IsFractionRing O K]
  [IsFractionRing S L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.isCenteredAt_of_valuation_lt_one (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O)
    (q : Ideal S) (a : S)
    (hother : ∀ Q : Ideal S, Q.IsPrime → Q.comap (algebraMap O S) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q)
    (ε : L →ₐ[K] C) (hε : V.valuation (ε (algebraMap S L a)) < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε := by
  obtain ⟨Q, hQ, hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isPrime_center (S := S) V hV ε
  have hcomap : Q.comap (algebraMap O S) = IsLocalRing.maximalIdeal O := by
    ext x
    rw [Ideal.mem_comap, hmem, ← IsScalarTower.algebraMap_apply O S L, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.embedding_algebraMap, hloc]
  have hQq : Q = q := by
    by_contra hne
    have h1 := hother Q hQ hcomap hne
    have h2 : a ∈ Q := (hmem a).mpr hε
    have : (1 : S) ∈ Q := by simpa using Q.sub_mem h2 h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr this)
  intro s
  rw [← hmem, hQq]

omit [IsDomain S] [IsAlgClosed C] [IsFractionRing O K] [IsFractionRing S L] [IsIntegrallyClosed O] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.comap_center_eq_maximalIdeal (V : ValuationSubring C)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O) (ε : L →ₐ[K] C) (Q : Ideal S)
    (hmem : ∀ s : S, s ∈ Q ↔ V.valuation (ε (algebraMap S L s)) < 1) :
    Q.comap (algebraMap O S) = IsLocalRing.maximalIdeal O := by
  ext x
  rw [Ideal.mem_comap, hmem, ← IsScalarTower.algebraMap_apply O S L, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.embedding_algebraMap, hloc]

omit [IsIntegrallyClosed O] [IsDomain S] [IsFractionRing O K] [IsFractionRing S L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.adjoin_eq_top_of_unique_isCenteredAt (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O)
    (q : Ideal S) (a : S) (ha : a ∈ q)
    (hother : ∀ Q : Ideal S, Q.IsPrime → Q.comap (algebraMap O S) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (ε₀ : L →ₐ[K] C) (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₀)
    (huniq : ∀ ε₁ ε₂ : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₂ → ε₁ = ε₂) :
    K⟮algebraMap S L a⟯ = ⊤ := by
  by_contra hF
  let F := K⟮algebraMap S L a⟯
  let _ : Algebra F C := ((ε₀ : L →+* C).comp (algebraMap F L)).toAlgebra
  have : Algebra.IsSeparable F L := Algebra.isSeparable_tower_top_of_isSeparable K F L
  have hcard : Nat.card (L →ₐ[F] C) = Module.finrank F L := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed F L C, Field.finSepDegree_eq_finrank_of_isSeparable]
  have h1 : 1 < Nat.card (L →ₐ[F] C) := by
    have hne : Module.finrank F L ≠ 1 := fun h =>
      hF (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    have hpos : 0 < Module.finrank F L := Module.finrank_pos
    omega
  have : Finite (L →ₐ[F] C) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (L →ₐ[F] C) := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne (L →ₐ[F] C)
  have lift : ∀ g : L →ₐ[F] C, ∃ g' : L →ₐ[K] C, ∀ x, g' x = g x := by
    intro g
    refine ⟨{ (g : L →+* C) with commutes' := fun k => ?_ }, fun x => rfl⟩
    change g (algebraMap K L k) = algebraMap K C k
    rw [IsScalarTower.algebraMap_apply K F L, g.commutes]
    change ε₀ (algebraMap F L (algebraMap K F k)) = _
    rw [← IsScalarTower.algebraMap_apply K F L, ε₀.commutes]
  have hval : ∀ g : L →ₐ[F] C, g (algebraMap S L a) = ε₀ (algebraMap S L a) := by
    intro g
    have e : algebraMap S L a = algebraMap F L ⟨algebraMap S L a, mem_adjoin_simple_self K _⟩ :=
      rfl
    rw [e, g.commutes]
    rfl
  have hcen : ∀ g' : L →ₐ[K] C, g' (algebraMap S L a) = ε₀ (algebraMap S L a) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q g' := fun g' h =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.isCenteredAt_of_valuation_lt_one V hV hloc q a hother g' (by rw [h]; exact (h₀ a).mpr ha)
  obtain ⟨g₁', hg₁⟩ := lift g₁
  obtain ⟨g₂', hg₂⟩ := lift g₂
  have h12 := huniq g₁' g₂' (hcen _ (by rw [hg₁, hval])) (hcen _ (by rw [hg₂, hval]))
  apply hne
  ext x
  rw [← hg₁, ← hg₂, h12]

omit [IsDomain S] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.adjoin_eq_top_and_aeval_derivative_minpoly_not_mem (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O)
    (q : Ideal S) (a : S) (ha : a ∈ q)
    (hother : ∀ Q : Ideal S, Q.IsPrime → Q.comap (algebraMap O S) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hex : ∃ ε : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε)
    (huniq : ∀ ε₁ ε₂ : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε₂ → ε₁ = ε₂) :
    K⟮algebraMap S L a⟯ = ⊤ ∧ aeval a (derivative (minpoly O a)) ∉ q := by
  classical
  obtain ⟨ε₀, h₀⟩ := hex
  have hprim := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.adjoin_eq_top_of_unique_isCenteredAt V hV hloc q a ha hother ε₀ h₀ huniq
  refine ⟨hprim, fun hmem => ?_⟩
  have hint : IsIntegral O (algebraMap S L a) :=
    (Algebra.IsIntegral.isIntegral (R := O) a).map (IsScalarTower.toAlgHom O S L)
  have hintK : IsIntegral K (algebraMap S L a) := hint.tower_top
  have hp : minpoly K (algebraMap S L a) = (minpoly O a).map (algebraMap O K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      minpoly.algebraMap_eq (IsFractionRing.injective S L)]
  set r₀ := ε₀ (algebraMap S L a) with hr₀
  set P := (minpoly K (algebraMap S L a)).map (algebraMap K C) with hP
  have hkey : ε₀ (algebraMap S L (aeval a (derivative (minpoly O a)))) = eval r₀ (derivative P) := by
    rw [← aeval_algebraMap_apply L a, ← aeval_map_algebraMap K (algebraMap S L a),
      ← derivative_map, ← hp, ← aeval_algHom_apply, aeval_def, ← eval_map, hP, derivative_map]
  have hPm : P.Monic := (minpoly.monic hintK).map _
  have hP0 : P ≠ 0 := hPm.ne_zero
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hsep : P.Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K (algebraMap S L a))
  have hnd : P.roots.Nodup := nodup_roots hsep
  have hr₀root : r₀ ∈ P.roots := by
    rw [mem_roots hP0, IsRoot, hP, eval_map, ← aeval_def, hr₀, aeval_algHom_apply, minpoly.aeval,
      map_zero]
  have hder := hsplit.eval_root_derivative hPm hr₀root
  have hv0 : V.valuation r₀ < 1 := (h₀ a).mpr ha
  have hfac : ∀ r ∈ P.roots.erase r₀, V.valuation (r₀ - r) = 1 := by
    intro r hr
    rw [hnd.mem_erase_iff] at hr
    obtain ⟨hne, hrP⟩ := hr
    have hra : r ∈ (minpoly K (algebraMap S L a)).aroots C := hrP
    let φ := (algHomAdjoinIntegralEquiv K hintK).symm ⟨r, hra⟩
    let ε : L →ₐ[K] C := φ.comp ((IntermediateField.equivOfEq hprim.symm).toAlgHom.comp
      (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
    have hεa : ε (algebraMap S L a) = r :=
      algHomAdjoinIntegralEquiv_symm_apply_gen K hintK ⟨r, hra⟩
    obtain ⟨Q, hQ, hmemQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isPrime_center (S := S) V hV ε
    have hQq : Q ≠ q := by
      intro hQq
      have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε := fun s => by rw [← hmemQ, hQq]
      exact hne (by rw [← hεa, huniq ε ε₀ hc h₀])
    have h1 := (hmemQ (a - 1)).mp (hother Q hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.comap_center_eq_maximalIdeal V hloc ε Q hmemQ) hQq)
    rw [map_sub, map_one, map_sub, map_one, hεa] at h1
    have h2 : V.valuation (r₀ - (r - 1)) < 1 := Valuation.map_sub_lt _ hv0 h1
    have h3 : r₀ - r = (r₀ - (r - 1)) + (-1) := by ring
    rw [h3, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_one]),
      Valuation.map_neg, Valuation.map_one]
  have hone : V.valuation (eval r₀ (derivative P)) = 1 := by
    rw [hder, map_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hfac r hr
  have hlt := (h₀ _).mpr hmem
  rw [hkey, hone] at hlt
  exact lt_irrefl _ hlt

end
end

end Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.PrimitiveElementCenters
