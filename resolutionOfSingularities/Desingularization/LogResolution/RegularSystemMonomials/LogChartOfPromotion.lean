import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {K : Type u} [Field K]

def promotedMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin (r + 1) → ℤ) where
  carrier := {a | Fin.init a ∈ Q ∧ 0 ≤ a (Fin.last r)}
  add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, add_nonneg ha.2 hb.2⟩
  zero_mem' := ⟨Q.zero_mem, le_rfl⟩

lemma laurentMonomial_snoc_eq_mul_zpow {r : ℕ} (e : Fin r → Kˣ) (t : Kˣ) (a : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e t) a = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Fin.init a) * (t : K) ^ a (Fin.last r) := by
  simp only [LogCharts.laurentMonomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init,
    Units.val_mul, Units.val_zpow_eq_zpow_val]

def promoteExponent (r : ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) :=
  AddMonoidHom.mk' (fun a => Fin.snoc (α := fun _ => ℤ) a 0) (by
    intro a b; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp)

lemma promoteExponent_apply {r : ℕ} (a : Fin r → ℤ) : Desingularization.LogResolution.RegularSystemMonomials.promoteExponent r a = Fin.snoc (α := fun _ => ℤ) a 0 := rfl

private lemma mem_promotedMonoid_iff {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin (r + 1) → ℤ) :
    a ∈ Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q ↔ Fin.init a ∈ Q ∧ 0 ≤ a (Fin.last r) :=
  Iff.rfl

lemma promoteExponent_mem_promotedMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) {a : Fin r → ℤ} (ha : a ∈ Q) : Desingularization.LogResolution.RegularSystemMonomials.promoteExponent r a ∈ Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q := by
  rw [mem_promotedMonoid_iff, promoteExponent_apply, Fin.init_snoc]
  exact ⟨ha, by simp⟩

private lemma init_single_last (r : ℕ) : Fin.init (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) = 0 := by
  funext i
  simp [Fin.init, Fin.castSucc_ne_last]

lemma single_last_mem_promotedMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) ∈ Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q := by
  rw [mem_promotedMonoid_iff, init_single_last]
  exact ⟨Q.zero_mem, by simp⟩

lemma eq_promoteExponent_add_smul_single_last {r : ℕ} (a : Fin (r + 1) → ℤ) :
    a = Desingularization.LogResolution.RegularSystemMonomials.promoteExponent r (Fin.init a) + a (Fin.last r) • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [promoteExponent_apply]
  · simp [promoteExponent_apply, Fin.init, Fin.castSucc_ne_last]

lemma promotedMonoid_fg {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) : (Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q).FG := by
  classical
  have heq : promotedMonoid Q = Q.map (promoteExponent r) ⊔
      AddSubmonoid.closure {(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)} := by
    apply le_antisymm
    · intro a ha
      rw [mem_promotedMonoid_iff] at ha
      have hmap : promoteExponent r (Fin.init a) ∈ Q.map (promoteExponent r) :=
        AddSubmonoid.mem_map_of_mem _ ha.1
      have hs : (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) ∈
          AddSubmonoid.closure {(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)} :=
        AddSubmonoid.subset_closure (Set.mem_singleton _)
      have hsm : a (Fin.last r) • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) ∈
          AddSubmonoid.closure {(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)} := by
        have h := AddSubmonoid.nsmul_mem _ hs (a (Fin.last r)).toNat
        rwa [← natCast_zsmul, Int.toNat_of_nonneg ha.2] at h
      have hsum := AddSubmonoid.add_mem _ (AddSubmonoid.mem_sup_left (T := AddSubmonoid.closure
        {(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)}) hmap) (AddSubmonoid.mem_sup_right hsm)
      rwa [← eq_promoteExponent_add_smul_single_last a] at hsum
    · refine sup_le ?_ ?_
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.1 hx
        exact promoteExponent_mem_promotedMonoid Q hb
      · rw [AddSubmonoid.closure_le, Set.singleton_subset_iff]
        exact single_last_mem_promotedMonoid Q
  rw [heq]
  obtain ⟨S, hS, hfin⟩ := (AddSubmonoid.fg_iff _).1 (AddSubmonoid.FG.map hQ (promoteExponent r))
  refine (AddSubmonoid.fg_iff _).2 ⟨S ∪ {(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)}, ?_,
    hfin.union (Set.finite_singleton _)⟩
  rw [AddSubmonoid.closure_union, hS]

lemma promotedMonoid_saturated {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hs : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q → a ∈ Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q := by
  intro a n hn h
  rw [mem_promotedMonoid_iff] at h ⊢
  have hinit : Fin.init (n • a) = n • Fin.init a := by
    funext i
    simp [Fin.init]
  refine ⟨hs (Fin.init a) n hn (hinit ▸ h.1), ?_⟩
  have h2 := h.2
  simp only [Pi.smul_apply, nsmul_eq_mul] at h2
  by_contra hneg
  rw [not_le] at hneg
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

lemma closure_promotedMonoid_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hcl : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    AddSubgroup.closure (Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q : Set (Fin (r + 1) → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [eq_promoteExponent_add_smul_single_last a]
  refine add_mem ?_ (zsmul_mem (AddSubgroup.subset_closure (single_last_mem_promotedMonoid Q)) _)
  have h1 : Fin.init a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hcl]
    exact AddSubgroup.mem_top _
  have h2 : promoteExponent r (Fin.init a) ∈ (AddSubgroup.closure (Q : Set (Fin r → ℤ))).map (promoteExponent r) :=
    AddSubgroup.mem_map_of_mem _ h1
  rw [AddMonoidHom.map_closure] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, hb, rfl⟩
  exact promoteExponent_mem_promotedMonoid Q hb

lemma laurentMonomial_snoc_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (t : Kˣ) (a : Fin (r + 1) → ℤ) (ha : 0 ≤ a (Fin.last r)) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e t) a = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Fin.init a) * (t : K) ^ (a (Fin.last r)).toNat := by
  rw [laurentMonomial_snoc_eq_mul_zpow, ← zpow_natCast, Int.toNat_of_nonneg ha]

lemma laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = (1 : K) := by
  simp [LogCharts.laurentMonomial]

lemma monomialSubalgebra_of_promotion {k : Type u} [Field k] [Algebra k K] {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin (c + 1) → K) (W : Fin d → K) (l : Fin (c + 1)) (t : Kˣ) (ht : (t : K) = y l) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := k) (Fin.snoc (α := fun _ => Kˣ) e t) (Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q) (fun i => y (l.succAbove i)) W =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := k) e Q y W := by
  unfold LogCharts.monomialSubalgebra
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro f ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [mem_promotedMonoid_iff] at ha
      rw [laurentMonomial_snoc_of_nonneg e t a ha.2, ht]
      refine mul_mem (Algebra.subset_adjoin ?_) (pow_mem (Algebra.subset_adjoin ?_) _)
      · exact Or.inl (Or.inl ⟨_, ha.1, rfl⟩)
      · exact Or.inl (Or.inr ⟨l, rfl⟩)
    · refine Algebra.subset_adjoin ?_
      exact Or.inl (Or.inr ⟨l.succAbove j, rfl⟩)
    · refine Algebra.subset_adjoin ?_
      exact Or.inr ⟨j, rfl⟩
  · apply Algebra.adjoin_le
    rintro f ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · have hpa : (promoteExponent r a) (Fin.last r) = 0 := by simp [promoteExponent_apply]
      have hlm : LogCharts.laurentMonomial e a =
          LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e t) (promoteExponent r a) := by
        rw [laurentMonomial_snoc_of_nonneg e t (promoteExponent r a) (le_of_eq hpa.symm), hpa,
          promoteExponent_apply, Fin.init_snoc]
        simp
      rw [hlm]
      refine Algebra.subset_adjoin ?_
      exact Or.inl (Or.inl ⟨_, promoteExponent_mem_promotedMonoid Q ha, rfl⟩)
    · by_cases hi : i = l
      · have hlm : y i = LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e t)
            (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) := by
          rw [laurentMonomial_snoc_of_nonneg e t (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ) (by simp),
            init_single_last, laurentMonomial_zero, hi, ← ht]
          simp
        rw [hlm]
        refine Algebra.subset_adjoin ?_
        exact Or.inl (Or.inl ⟨_, single_last_mem_promotedMonoid Q, rfl⟩)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        refine Algebra.subset_adjoin ?_
        exact Or.inl (Or.inr ⟨j, rfl⟩)
    · refine Algebra.subset_adjoin ?_
      exact Or.inr ⟨j, rfl⟩

lemma monomialsLinearIndependent_of_promotion {k : Type u} [Field k] [Algebra k K] {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin (c + 1) → K) (W : Fin d → K) (l : Fin (c + 1)) (t : Kˣ) (ht : (t : K) = y l)
    (hi : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) e Q y W) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) (Fin.snoc (α := fun _ => Kˣ) e t) (Desingularization.LogResolution.RegularSystemMonomials.promotedMonoid Q) (fun i => y (l.succAbove i)) W := by
  unfold LogCharts.MonomialsLinearIndependent at hi ⊢
  let φ : ↥(promotedMonoid Q) × (Fin c ⊕ Fin d →₀ ℕ) → ↥Q × (Fin (c + 1) ⊕ Fin d →₀ ℕ) := fun x =>
    (⟨Fin.init (x.1 : Fin (r + 1) → ℤ), ((mem_promotedMonoid_iff Q _).1 x.1.2).1⟩,
      Finsupp.mapDomain (Sum.map l.succAbove id) x.2 +
        Finsupp.single (Sum.inl l) ((x.1 : Fin (r + 1) → ℤ) (Fin.last r)).toNat)
  have hinj : Function.Injective (Sum.map l.succAbove (id : Fin d → Fin d)) :=
    Sum.map_injective.2 ⟨Fin.succAbove_right_injective, Function.injective_id⟩
  have hnot : Sum.inl l ∉ Set.range (Sum.map l.succAbove (id : Fin d → Fin d)) := by
    rintro ⟨x, hx⟩
    rcases x with i | j
    · simp only [Sum.map_inl, Sum.inl.injEq] at hx
      exact Fin.succAbove_ne l i hx
    · simp at hx
  have hφ : Function.Injective φ := by
    rintro ⟨⟨a, ha⟩, m⟩ ⟨⟨b, hb⟩, n⟩ h
    simp only [φ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := congrArg (fun f => f (Sum.inl l)) h2
    simp only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.single_eq_same,
      zero_add] at h3
    have ha2 := ((mem_promotedMonoid_iff Q a).1 ha).2
    have hb2 := ((mem_promotedMonoid_iff Q b).1 hb).2
    have hal : a (Fin.last r) = b (Fin.last r) := by
      rw [← Int.toNat_of_nonneg ha2, ← Int.toNat_of_nonneg hb2, h3]
    have hab : a = b := by
      rw [eq_promoteExponent_add_smul_single_last a, eq_promoteExponent_add_smul_single_last b, h1, hal]
    subst hab
    have hmn := Finsupp.mapDomain_injective hinj (add_right_cancel h2)
    subst hmn
    rfl
  convert hi.comp φ hφ using 1
  funext x
  obtain ⟨⟨a, ha⟩, m⟩ := x
  simp only [Function.comp_apply, φ]
  rw [laurentMonomial_snoc_of_nonneg e t a ((mem_promotedMonoid_iff Q a).1 ha).2,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i n => Sum.elim y W i ^ n) (pow_zero _)]
  simp only [Sum.elim_inl, ← ht]
  have hprod : (m.prod fun i n => Sum.elim y W (Sum.map l.succAbove id i) ^ n) =
      m.prod fun i n => Sum.elim (fun i => y (l.succAbove i)) W i ^ n :=
    Finsupp.prod_congr (fun i _ => by rcases i with i | i <;> rfl)
  rw [hprod]
  ring

end

theorem isLogChartOfPromotion_of_unramified (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hU : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfUnramified k) : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfPromotion k := by
  intro K _ _ π π' A r c d e Q y W a₀ l t h ht hrad
  obtain ⟨hA, hfg, hsat, hcl, ⟨hle, het⟩, hli, ha₀, hpow, -⟩ := h
  refine ⟨promotedMonoid Q, fun a => Iff.rfl, ?_⟩
  unfold LogCharts.IsEtaleLogChart
  refine ⟨hA, promotedMonoid_fg hfg, promotedMonoid_saturated hsat, closure_promotedMonoid_eq_top hcl, ?_,
    monomialsLinearIndependent_of_promotion e Q y W l t ht hli, ?_, ?_, ?_⟩
  · rw [monomialSubalgebra_of_promotion e Q y W l t ht]
    exact ⟨hle, het⟩
  · rw [mem_promotedMonoid_iff, Fin.init_snoc, Fin.snoc_last]
    exact ⟨ha₀, zero_le_one⟩
  · intro a ha
    rw [mem_promotedMonoid_iff] at ha
    obtain ⟨n, hn⟩ := hpow _ ha.1
    refine ⟨n + (a (Fin.last r)).toNat, ?_⟩
    rw [mem_promotedMonoid_iff]
    have hm : ((a (Fin.last r)).toNat : ℤ) = a (Fin.last r) := Int.toNat_of_nonneg ha.2
    constructor
    · have key : Fin.init ((n + (a (Fin.last r)).toNat) • Fin.snoc (α := fun _ => ℤ) a₀ 1 - a) =
          (n • a₀ - Fin.init a) + (a (Fin.last r)).toNat • a₀ := by
        funext i
        simp only [Fin.init, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Fin.snoc_castSucc, add_smul]
        abel
      rw [key]
      exact add_mem hn (nsmul_mem ha₀ _)
    · rw [Pi.sub_apply, Pi.smul_apply, Fin.snoc_last, nsmul_eq_mul, mul_one]
      push_cast
      omega
  · intro R hR
    rw [hrad R hR, laurentMonomial_snoc_eq_mul_zpow, Fin.init_snoc, Fin.snoc_last, zpow_one, ht]

end Desingularization.LogResolution.RegularSystemMonomials
