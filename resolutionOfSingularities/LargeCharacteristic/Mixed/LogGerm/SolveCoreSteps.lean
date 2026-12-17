import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Invariant.SpecialisationParameters

noncomputable section

open scoped ENNReal

namespace LargeCharacteristic.Mixed

open MonicSystem

section Grading

variable {σ κ : Type*} [Fintype σ] [Field κ]

def solveCoreHom (e : σ → ℕ) (D : ℕ) (g : MvPowerSeries σ κ) : Prop :=
  ∀ b : σ →₀ ℕ, MvPowerSeries.coeff b g ≠ 0 → ∑ s, b s * e s = D

def solveCoreHomZ (δ : σ → ℤ) (g : MvPowerSeries σ κ) : Prop :=
  ∀ b : σ →₀ ℕ, MvPowerSeries.coeff b g ≠ 0 → ∑ s, (b s : ℤ) * δ s = 0

end Grading

section Flat

variable (ρ τ κ : Type*) [Field κ]

private def solveCoreFlatN2Fun (P : MvPowerSeries τ (MvPowerSeries ρ κ)) :
    MvPowerSeries (ρ ⊕ τ) κ :=
  fun m => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1
    (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 P)

private def solveCoreFlatN2Inv (Q : MvPowerSeries (ρ ⊕ τ) κ) :
    MvPowerSeries τ (MvPowerSeries ρ κ) :=
  fun y x => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) Q

variable {ρ τ κ}

private theorem solveCoreFlatN2_coeffFun (P : MvPowerSeries τ (MvPowerSeries ρ κ))
    (m : ρ ⊕ τ →₀ ℕ) :
    MvPowerSeries.coeff m (solveCoreFlatN2Fun ρ τ κ P) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1
        (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 P) := rfl

private theorem solveCoreFlatN2_coeffInv (Q : MvPowerSeries (ρ ⊕ τ) κ) (x : ρ →₀ ℕ)
    (y : τ →₀ ℕ) :
    MvPowerSeries.coeff x (MvPowerSeries.coeff y (solveCoreFlatN2Inv ρ τ κ Q)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) Q := rfl

private theorem solveCoreFlatN2_mul (P Q : MvPowerSeries τ (MvPowerSeries ρ κ)) :
    solveCoreFlatN2Fun ρ τ κ (P * Q) = solveCoreFlatN2Fun ρ τ κ P * solveCoreFlatN2Fun ρ τ κ Q := by
  classical
  ext m
  rw [solveCoreFlatN2_coeffFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  simp only [MvPowerSeries.coeff_mul, solveCoreFlatN2_coeffFun]
  rw [Finset.sum_sigma']
  set e := (Finsupp.sumFinsuppAddEquivProdFinsupp : (ρ ⊕ τ →₀ ℕ) ≃+ _)
  have he : ∀ u : ρ ⊕ τ →₀ ℕ, Finsupp.sumFinsuppEquivProdFinsupp u = e u := fun _ => rfl
  refine Finset.sum_bij' (fun z _ => (e.symm (z.2.1, z.1.1), e.symm (z.2.2, z.1.2)))
    (fun z _ => ⟨((e z.1).2, (e z.2).2), ((e z.1).1, (e z.2).1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← map_add, Prod.mk_add_mk, h.1, h.2, he]
    simp
  · rintro ⟨u, v⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, he, ← h, map_add, Prod.fst_add,
      Prod.snd_add, and_self]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp
  · rintro ⟨u, v⟩ _
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp [he]

variable (ρ τ κ)

def solveCoreFlat : MvPowerSeries τ (MvPowerSeries ρ κ) ≃+* MvPowerSeries (ρ ⊕ τ) κ where
  toFun := solveCoreFlatN2Fun ρ τ κ
  invFun := solveCoreFlatN2Inv ρ τ κ
  left_inv P := by
    ext y x
    rw [solveCoreFlatN2_coeffInv, solveCoreFlatN2_coeffFun]
    simp
  right_inv Q := by
    ext m
    rw [solveCoreFlatN2_coeffFun, solveCoreFlatN2_coeffInv]
    simp
  map_mul' := solveCoreFlatN2_mul
  map_add' P Q := by
    ext m
    simp [solveCoreFlatN2_coeffFun]

variable {ρ τ κ}

theorem solveCoreFlat_coeff (P : MvPowerSeries τ (MvPowerSeries ρ κ)) (m : ρ ⊕ τ →₀ ℕ) :
    MvPowerSeries.coeff m (solveCoreFlat ρ τ κ P) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1
        (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2 P) := rfl

end Flat

section Chain

variable {κ : Type*} [Field κ]

private theorem solveCoreN2_killCompl_trans {α β γ : Type*} (e : α ↪ β) (e' : β ↪ γ)
    (q : MvPowerSeries γ κ) :
    MvPowerSeries.killCompl (R := κ) e (MvPowerSeries.killCompl (R := κ) e' q) =
      MvPowerSeries.killCompl (R := κ) (e.trans e') q := by
  ext x
  rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl,
    Finsupp.embDomain_trans_apply]

private def solveCoreN2Emb (ρ : Type*) (n : ℕ) : ρ ⊕ Fin n ↪ ρ ⊕ Fin (n + 1) :=
  Function.Embedding.sumMap (Function.Embedding.refl ρ) Fin.castSuccEmb

private theorem solveCoreN2_range (ρ : Type*) (n : ℕ) (s : ρ ⊕ Fin (n + 1))
    (hs : s ≠ Sum.inr (Fin.last n)) : s ∈ Set.range (solveCoreN2Emb ρ n) := by
  rcases s with r | i
  · exact ⟨Sum.inl r, rfl⟩
  · have hi : i ≠ Fin.last n := fun h => hs (by rw [h])
    exact ⟨Sum.inr (i.castPred hi), by simp [solveCoreN2Emb]⟩

private theorem solveCoreN2_last_notMem (ρ : Type*) (n : ℕ) :
    Sum.inr (Fin.last n) ∉ Set.range (solveCoreN2Emb ρ n) := by
  rintro ⟨s, hs⟩
  rcases s with r | i
  · simp [solveCoreN2Emb] at hs
  · simp [solveCoreN2Emb] at hs

private theorem solveCoreN2_ker (ρ : Type*) (n : ℕ) :
    RingHom.ker (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)).toRingHom =
      Ideal.span {MvPowerSeries.X (Sum.inr (Fin.last n))} := by
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
  constructor
  · intro hq m hm
    have hmem : m ∈ Set.range (Finsupp.embDomain (solveCoreN2Emb ρ n)) := by
      rw [Finsupp.mem_range_embDomain_iff]
      intro s hs
      refine solveCoreN2_range ρ n s ?_
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hs) hm
    obtain ⟨x, rfl⟩ := hmem
    have h1 : MvPowerSeries.coeff x (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n) q) = 0 := by
      rw [show MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n) q = 0 from hq, map_zero]
    rwa [MvPowerSeries.coeff_killCompl] at h1
  · intro hq
    show MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n) q = 0
    ext x
    rw [MvPowerSeries.coeff_killCompl, map_zero]
    exact hq _ (Finsupp.embDomain_of_notMem_range _ _ _ (solveCoreN2_last_notMem ρ n))

private theorem solveCoreN2_rename_kill0 (ρ : Type*) (q : MvPowerSeries (ρ ⊕ Fin 0) κ) :
    MvPowerSeries.rename (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0)
      (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0) q) = q := by
  ext m
  have hmem : m ∈ Set.range (Finsupp.embDomain (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0)) := by
    rw [Finsupp.mem_range_embDomain_iff]
    intro s _
    rcases s with r | i
    · exact ⟨r, rfl⟩
    · exact i.elim0
  obtain ⟨x, rfl⟩ := hmem
  rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_killCompl]

private def solveCoreN2Equiv0 (ρ : Type*) : MvPowerSeries (ρ ⊕ Fin 0) κ ≃+* MvPowerSeries ρ κ :=
  { (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0)).toRingHom with
    invFun := MvPowerSeries.rename (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0)
    left_inv := solveCoreN2_rename_kill0 ρ
    right_inv := fun q => MvPowerSeries.killCompl_rename_app q }

private theorem solveCoreN2_chainAux {p N : ℕ} [Fact p.Prime] [CharP κ p] [NeZero N] {ι : Type*}
    [Finite ι] (g : Gauge N) (hg : g.Good p) {ρ : Type*} [Fintype ρ] :
    ∀ (n : ℕ), Fintype.card ρ + n ≤ N → ∀ (F : MonicSystem (MvPowerSeries (ρ ⊕ Fin n) κ) ι),
    (F.map (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).inv g
        ≤ F.inv g ∧
      ∀ (c : ι → MvPowerSeries (ρ ⊕ Fin n) κ) (v : Centre (ρ ⊕ Fin n) κ), F.IsOptimal g c v →
        (F.map (MvPowerSeries.killCompl (R := κ)
          (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).inv g = F.inv g →
        ∃ v' : Centre ρ κ, (F.map (MvPowerSeries.killCompl (R := κ)
            (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).IsOptimal g
            (fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n) (c i)) v' ∧
          ∀ a, v'.ideal a = (v.ideal a).map
            (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom
  | 0, _, F => by
    have hα : (solveCoreN2Equiv0 (κ := κ) ρ).toRingHom =
        (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin 0)).toRingHom :=
      RingHom.ext fun _ => rfl
    have hinv := F.inv_map_ringEquiv (solveCoreN2Equiv0 (κ := κ) ρ) (Equiv.sumEmpty ρ (Fin 0)) g
    rw [hα] at hinv
    refine ⟨hinv.le, fun c v hopt _ => ?_⟩
    obtain ⟨v', h1, h2⟩ :=
      IsOptimal.map_ringEquiv F (solveCoreN2Equiv0 (κ := κ) ρ) (Equiv.sumEmpty ρ (Fin 0)) g hopt
    rw [hα] at h1 h2
    exact ⟨v', h1, h2⟩
  | n + 1, hcard, F => by
    have hπ : Function.Surjective (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)) :=
      fun q => ⟨MvPowerSeries.rename (R := κ) (solveCoreN2Emb ρ n) q,
        MvPowerSeries.killCompl_rename_app q⟩
    have hker := solveCoreN2_ker (κ := κ) ρ n
    have hlin : linearPart (MvPowerSeries.X (Sum.inr (Fin.last n)) :
        MvPowerSeries (ρ ⊕ Fin (n + 1)) κ) ≠ 0 := by
      classical
      intro h
      have := congrFun h (Sum.inr (Fin.last n))
      rw [linearPart_X] at this
      simp at this
    have hcard' : Fintype.card (ρ ⊕ Fin n) + 1 = Fintype.card (ρ ⊕ Fin (n + 1)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hσ : Fintype.card (ρ ⊕ Fin (n + 1)) ≤ N := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    have hemb : (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n).trans (solveCoreN2Emb ρ n) =
        Function.Embedding.inl :=
      Function.Embedding.ext fun _ => rfl
    have hkill : ∀ q : MvPowerSeries (ρ ⊕ Fin (n + 1)) κ,
        MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)
          (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n) q) =
        MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (n + 1)) q := by
      intro q
      rw [solveCoreN2_killCompl_trans, hemb]
    have hcomp : (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom.comp
        (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)).toRingHom =
        (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (n + 1))).toRingHom :=
      RingHom.ext hkill
    have hFF : (F.map (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)).toRingHom).map
        (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom =
        F.map (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (n + 1))).toRingHom := by
      rw [MonicSystem.map_map, hcomp]
    have IH := solveCoreN2_chainAux g hg n (by omega)
      (F.map (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)).toRingHom)
    have hle := F.inv_map_hyperplane_le g hg hσ (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n))
      hπ _ hker hlin hcard'
    rw [hFF] at IH
    refine ⟨IH.1.trans hle, fun c v hopt heq => ?_⟩
    have heq' : (F.map (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)).toRingHom).inv g =
        F.inv g :=
      le_antisymm hle (by rw [← heq]; exact IH.1)
    obtain ⟨-, v'', hopt'', hI''⟩ := IsOptimal.hyperplane F g hg hσ
      (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n)) hπ _ hker hlin hcard' hopt heq'
    obtain ⟨v', hopt', hI'⟩ := IH.2 _ v'' hopt'' (heq.trans heq'.symm)
    have hfun : (fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)
        (MvPowerSeries.killCompl (R := κ) (solveCoreN2Emb ρ n) (c i))) =
        fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin (n + 1)) (c i) :=
      funext fun i => hkill (c i)
    rw [hfun] at hopt'
    refine ⟨v', hopt', fun a => ?_⟩
    rw [hI' a, hI'' a, Ideal.map_map, hcomp]

theorem solveCore_chain {p N : ℕ} [Fact p.Prime] [CharP κ p] [NeZero N] {ι : Type*} [Finite ι]
    (g : Gauge N) (hg : g.Good p) {ρ : Type*} [Fintype ρ] (n : ℕ)
    (hcard : Fintype.card ρ + n ≤ N) (F : MonicSystem (MvPowerSeries (ρ ⊕ Fin n) κ) ι) :
    (F.map (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).inv g
        ≤ F.inv g ∧
      ∀ (c : ι → MvPowerSeries (ρ ⊕ Fin n) κ) (v : Centre (ρ ⊕ Fin n) κ), F.IsOptimal g c v →
        (F.map (MvPowerSeries.killCompl (R := κ)
          (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).inv g = F.inv g →
        ∃ v' : Centre ρ κ, (F.map (MvPowerSeries.killCompl (R := κ)
            (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom).IsOptimal g
            (fun i => MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n) (c i)) v' ∧
          ∀ a, v'.ideal a = (v.ideal a).map
            (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ Fin n)).toRingHom :=
  solveCoreN2_chainAux g hg n hcard F

end Chain

section Stable

variable {σ κ : Type*} [Fintype σ] [Field κ]

private theorem solveCoreN2_taylor_scaleRoots {V : Type*} [CommRing V] (q : Polynomial V)
    (u x : V) (j : ℕ) :
    (Polynomial.taylor (u * x) (q.scaleRoots u)).coeff j =
      u ^ (q.natDegree - j) * (Polynomial.taylor x q).coeff j := by
  have h1 : (Polynomial.hasseDeriv j (q.scaleRoots u)).natDegree < q.natDegree + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_hasseDeriv_le _ _).trans
      (by rw [Polynomial.natDegree_scaleRoots]; omega)) (Nat.lt_succ_self _)
  have h2 : (Polynomial.hasseDeriv j q).natDegree < q.natDegree + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _))
      (Nat.lt_succ_self _)
  rw [Polynomial.taylor_coeff, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' h1,
    Polynomial.eval_eq_sum_range' h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, Polynomial.coeff_scaleRoots]
  by_cases h : i + j ≤ q.natDegree
  · have he : q.natDegree - j = (q.natDegree - (i + j)) + i := by omega
    rw [he, pow_add, mul_pow]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    ring

private theorem solveCoreN2_weightedScale_hom (e : σ → ℕ) (t : κ) (D : ℕ)
    {x : MvPowerSeries σ κ} (hx : solveCoreHom e D x) :
    weightedScale e t x = MvPowerSeries.C (t ^ D) * x := by
  ext b
  rw [MvPowerSeries.coeff_C_mul]
  show t ^ (∑ s, b s * e s) * MvPowerSeries.coeff b x = _
  by_cases hb : MvPowerSeries.coeff b x = 0
  · rw [hb, mul_zero, mul_zero]
  · rw [hx b hb]

theorem solveCore_isScalingStable {p N : ℕ} [Fact p.Prime] [CharP κ p] [NeZero N] {ι : Type*}
    [Finite ι] (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
    (F : MonicSystem (MvPowerSeries σ κ) ι) (e : σ → ℕ) (n : ℕ)
    (hF : ∀ i l, l ≤ F.deg → solveCoreHom e (l * n) ((F.f i).coeff (F.deg - l)))
    {c : ι → MvPowerSeries σ κ} {v : Centre σ κ} (hopt : F.IsOptimal g c v) :
    IsScalingStable e n c v := by
  intro t ht
  set α := scalingScaleEquiv (k := κ) e ht with hα
  set u : MvPowerSeries σ κ := MvPowerSeries.C (t ^ n) with hu
  set u' : MvPowerSeries σ κ := MvPowerSeries.C ((t ^ n)⁻¹) with hu'
  have htn : t ^ n ≠ 0 := pow_ne_zero _ ht
  have huu : u' * u = 1 := by
    rw [hu, hu', ← map_mul, inv_mul_cancel₀ htn, map_one]
  have hαx : ∀ x, α x = weightedScale e t x := fun x => scalingScaleEquiv_apply e ht x

  have hG : ∀ i, (F.map α.toRingHom).f i = (F.f i).scaleRoots u := by
    intro i
    refine Polynomial.ext fun j => ?_
    rw [MonicSystem.map_f, Polynomial.coeff_map, Polynomial.coeff_scaleRoots, F.natDegree_eq i]
    show α ((F.f i).coeff j) = _
    rw [hαx]
    by_cases hj : j ≤ F.deg
    · have hjl : j = F.deg - (F.deg - j) := by omega
      have hh := hF i (F.deg - j) (Nat.sub_le _ _)
      rw [← hjl] at hh
      rw [solveCoreN2_weightedScale_hom e t _ hh, hu, ← map_pow, ← pow_mul, mul_comm (F.deg - j) n,
        mul_comm]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.natDegree_eq i]; omega), ← hαx,
        map_zero, zero_mul]
  obtain ⟨v₁, hopt₁, hI₁⟩ := IsOptimal.map_ringEquiv F α (Equiv.refl σ) g hopt

  have hD : F.IsOptimal g (fun i => u' * α (c i)) v₁ := by
    refine ⟨⟨hopt₁.1.1, fun i l hl1 hl => ?_⟩, ?_⟩
    · have hq : F.f i = ((F.map α.toRingHom).f i).scaleRoots u' := by
        rw [hG, ← Polynomial.scaleRoots_mul, mul_comm, huu, Polynomial.scaleRoots_one]
      have hnat : ((F.map α.toRingHom).f i).natDegree = F.deg := (F.map α.toRingHom).natDegree_eq i
      rw [hq, solveCoreN2_taylor_scaleRoots, hnat]
      exact Ideal.mul_mem_left _ _ (hopt₁.1.2 i l hl1 hl)
    · rw [hopt₁.2, F.inv_map_ringEquiv α (Equiv.refl σ) g]
  obtain ⟨hvv, hcc⟩ := IsOptimal.pairEquiv F g hg hσ hopt hD
  refine ⟨fun a x hx => ?_, fun i => ?_⟩
  · rw [← hαx, hvv a, hI₁ a]
    exact Ideal.mem_map_of_mem _ hx
  · have h1 : weightedScale e t (c i) - t ^ n • c i = -u * (c i - u' * α (c i)) := by
      rw [← hαx, MvPowerSeries.smul_eq_C_mul, ← hu]
      linear_combination (-α (c i)) * huu
    rw [h1]
    exact Ideal.mul_mem_left _ _ (hcc i)

end Stable

section Compare

variable {σ κ : Type*} [Fintype σ] [Field κ]

private theorem solveCoreCmp_constantCoeff_familyMonomial (Y : σ → MvPowerSeries σ κ)
    (hY : ∀ s, MvPowerSeries.constantCoeff (Y s) = 0) {b : σ →₀ ℕ} (hb : b ≠ 0) :
    MvPowerSeries.constantCoeff (familyMonomial Y b) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (Finsupp.ext h)
  unfold familyMonomial
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [map_pow, hY s, zero_pow hs])

private theorem solveCoreCmp_linearPart_familyMonomial (Y : σ → MvPowerSeries σ κ)
    (hY : ∀ s, MvPowerSeries.constantCoeff (Y s) = 0) {b : σ →₀ ℕ} (hb : b ≠ 0) :
    linearPart (familyMonomial Y b) = 0 ∨ ∃ s, b = Finsupp.single s 1 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (Finsupp.ext h)
  have hle : Finsupp.single s 1 ≤ b := by
    rw [Finsupp.single_le_iff]
    omega
  by_cases hb' : b - Finsupp.single s 1 = 0
  · right
    refine ⟨s, ?_⟩
    have := add_tsub_cancel_of_le hle
    rw [hb', add_zero] at this
    exact this.symm
  · left
    have e : familyMonomial Y b = Y s * familyMonomial Y (b - Finsupp.single s 1) := by
      conv_lhs => rw [← add_tsub_cancel_of_le hle]
      rw [familyMonomial_add, familyMonomial_single]
    rw [e, specParams_linearPart_mul _ _ (solveCoreCmp_constantCoeff_familyMonomial Y hY hb'),
      hY s, zero_smul]

private theorem solveCoreCmp_linearPart_mem (C : Centre σ κ) {a : ℝ} (ha : 0 < a)
    {x : MvPowerSeries σ κ} (hx : x ∈ C.ideal a) :
    MvPowerSeries.constantCoeff x = 0 ∧ linearPart x ∈
      Submodule.span κ (Set.range fun s : {s // a ≤ C.w s} => linearPart (C.Y s.1)) := by
  classical
  have hY : ∀ s, MvPowerSeries.constantCoeff (C.Y s) = 0 := fun s =>
    mem_seriesMaximalIdeal.1 (C.isParameters.mem_maximalIdeal s)
  unfold Centre.ideal at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [exponentWeight_zero] at hb
      linarith
    refine ⟨solveCoreCmp_constantCoeff_familyMonomial C.Y hY hb0, ?_⟩
    rcases solveCoreCmp_linearPart_familyMonomial C.Y hY hb0 with h0 | ⟨s, rfl⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · rw [familyMonomial_single]
      rw [exponentWeight_single] at hb
      exact Submodule.subset_span ⟨⟨s, hb⟩, rfl⟩
  | zero =>
    refine ⟨map_zero _, ?_⟩
    rw [show linearPart (0 : MvPowerSeries σ κ) = 0 from (linearPartMap σ κ).map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨by rw [map_add, hx.1, hy.1, add_zero], ?_⟩
    rw [show linearPart (x + y) = linearPart x + linearPart y from (linearPartMap σ κ).map_add x y]
    exact Submodule.add_mem _ hx.2 hy.2
  | smul r x _ hx =>
    rw [smul_eq_mul]
    refine ⟨by rw [map_mul, hx.1, mul_zero], ?_⟩
    rw [specParams_linearPart_mul _ _ hx.1]
    exact Submodule.smul_mem _ _ hx.2

private theorem solveCoreCmp_card_le (C₁ C₂ : Centre σ κ) (hle : ∀ a, C₁.ideal a ≤ C₂.ideal a)
    {a : ℝ} (ha : 0 < a) :
    Fintype.card {s // a ≤ C₁.w s} ≤ Fintype.card {s // a ≤ C₂.w s} := by
  classical
  set L := Submodule.span κ (Set.range fun s : {s // a ≤ C₂.w s} => linearPart (C₂.Y s.1)) with hL
  have hmem : ∀ s : {s // a ≤ C₁.w s}, linearPart (C₁.Y s.1) ∈ L := fun s =>
    (solveCoreCmp_linearPart_mem C₂ ha
      (hle a (C₁.ideal_antitone s.2 (C₁.Y_mem_ideal s.1)))).2
  let v : {s // a ≤ C₁.w s} → L := fun s => ⟨linearPart (C₁.Y s.1), hmem s⟩
  have hv : LinearIndependent κ v := by
    apply LinearIndependent.of_comp L.subtype
    exact C₁.isParameters.linearIndependent.comp _ Subtype.val_injective
  calc Fintype.card {s // a ≤ C₁.w s} ≤ Module.finrank κ L := hv.fintype_card_le_finrank
    _ ≤ Fintype.card {s // a ≤ C₂.w s} := finrank_range_le_card _

private theorem solveCoreCmp_matching (w₁ w₂ : σ → ℝ) (h₂ : ∀ s, 0 ≤ w₂ s)
    (hcard : ∀ a : ℝ, 0 < a → Fintype.card {s // a ≤ w₁ s} ≤ Fintype.card {s // a ≤ w₂ s}) :
    ∃ e : σ ≃ σ, ∀ s, w₁ s ≤ w₂ (e s) := by
  classical
  let t : σ → Finset σ := fun s => Finset.univ.filter fun u => w₁ s ≤ w₂ u
  have hall : ∀ A : Finset σ, A.card ≤ (A.biUnion t).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    obtain ⟨s₀, hs₀, hmin⟩ := A.exists_min_image w₁ hA
    have hU : A.biUnion t = t s₀ := by
      apply le_antisymm
      · intro u hu
        obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.1 hu
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact (hmin s hs).trans hu
      · exact Finset.subset_biUnion_of_mem t hs₀
    rw [hU]
    have hA' : A.card ≤ Fintype.card {s // w₁ s₀ ≤ w₁ s} := by
      rw [Fintype.card_subtype]
      exact Finset.card_le_card fun s hs => by simpa using hmin s hs
    by_cases hpos : 0 < w₁ s₀
    · refine hA'.trans ((hcard _ hpos).trans ?_)
      rw [Fintype.card_subtype]
    · push Not at hpos
      have : t s₀ = Finset.univ := by
        ext u
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hpos.trans (h₂ u)
      rw [this]
      exact Finset.card_le_univ A
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, fun s => ?_⟩
  have := hft s
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem solveCore_centre_equiv {N : ℕ} (g : Gauge N) (hσ : Fintype.card σ ≤ N) (C₁ C₂ : Centre σ κ)
    (hle : ∀ a, C₁.ideal a ≤ C₂.ideal a) (hψ : g.psi C₂.w ≤ g.psi C₁.w) : C₁.Equiv C₂ := by
  classical
  obtain ⟨e, he⟩ := solveCoreCmp_matching C₁.w C₂.w C₂.nonneg
    (fun a ha => solveCoreCmp_card_le C₁ C₂ hle ha)
  have hψe : g.psi (C₂.w ∘ e) = g.psi C₂.w := g.psi_comp_equiv e C₂.w
  have heq : C₁.w = C₂.w ∘ e := by
    by_contra hne
    have hlt : C₁.w < C₂.w ∘ e := lt_of_le_of_ne (fun s => he s) hne
    have := g.psi_strictMono hσ hlt
    linarith
  have hP : IsParameters (C₁.Y ∘ e.symm) :=
    ⟨fun s => C₁.isParameters.mem_maximalIdeal _,
      C₁.isParameters.linearIndependent.comp _ e.symm.injective⟩
  have hmem : ∀ u, (C₁.Y ∘ e.symm) u ∈ C₂.ideal (C₂.w u) := by
    intro u
    have := hle (C₁.w (e.symm u)) (C₁.Y_mem_ideal (e.symm u))
    rwa [heq, Function.comp_apply, Equiv.apply_symm_apply] at this
  have h1 := C₂.equiv_of_mem_ideal hP hmem
  have h2 := scaling_centre_equiv_comp ⟨C₁.Y ∘ e.symm, C₂.w, hP, C₂.nonneg⟩ C₁ e
    (by funext s; simp) heq
  exact h2.trans h1

end Compare

section Decompose

variable {σ κ : Type*} [Fintype σ] [Field κ]

private theorem solveCoreC3_deg_add (e : σ → ℕ) {p q m : σ →₀ ℕ} (h : p + q = m) :
    ∑ s, m s * e s = ∑ s, p s * e s + ∑ s, q s * e s := by
  subst h
  simp [add_mul, Finset.sum_add_distrib]

private theorem solveCoreC3_hom_mul {e : σ → ℕ} {d d' : ℕ} {f g : MvPowerSeries σ κ}
    (hf : solveCoreHom e d f) (hg : solveCoreHom e d' g) : solveCoreHom e (d + d') (f * g) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_mul] at hb
  obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  rw [solveCoreC3_deg_add e hpq, hf pq.1 (left_ne_zero_of_mul hne),
    hg pq.2 (right_ne_zero_of_mul hne)]

private theorem solveCoreC3_hom_one (e : σ → ℕ) : solveCoreHom e 0 (1 : MvPowerSeries σ κ) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_one] at hb
  split_ifs at hb with h
  · subst h
    simp
  · exact absurd rfl hb

private theorem solveCoreC3_hom_pow {e : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ κ}
    (hf : solveCoreHom e d f) (n : ℕ) : solveCoreHom e (n * d) (f ^ n) := by
  induction n with
  | zero => simpa using solveCoreC3_hom_one (κ := κ) e
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact solveCoreC3_hom_mul ih hf

private theorem solveCoreC3_hom_familyMonomial {e : σ → ℕ} {Y : σ → MvPowerSeries σ κ}
    (hY : ∀ s, solveCoreHom e (e s) (Y s)) (b : σ →₀ ℕ) :
    solveCoreHom e (∑ s, b s * e s) (familyMonomial Y b) := by
  classical
  unfold familyMonomial
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using solveCoreC3_hom_one (κ := κ) e
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact solveCoreC3_hom_mul (solveCoreC3_hom_pow (hY a) (b a)) ih

private def solveCoreC3Fun (e : σ → ℕ) (D : ℕ) (f : MvPowerSeries σ κ) : MvPowerSeries σ κ :=
  fun m => if ∑ s, m s * e s = D then MvPowerSeries.coeff m f else 0

private theorem solveCoreC3_coeff_fun (e : σ → ℕ) (D : ℕ) (f : MvPowerSeries σ κ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (solveCoreC3Fun e D f) =
      if ∑ s, m s * e s = D then MvPowerSeries.coeff m f else 0 := rfl

private def solveCoreC3Comp (e : σ → ℕ) (D : ℕ) : MvPowerSeries σ κ →+ MvPowerSeries σ κ where
  toFun := solveCoreC3Fun e D
  map_zero' := by
    ext m
    rw [solveCoreC3_coeff_fun]
    simp
  map_add' f g := by
    ext m
    simp only [map_add, solveCoreC3_coeff_fun]
    split_ifs <;> simp

private theorem solveCoreC3_coeff_comp (e : σ → ℕ) (D : ℕ) (f : MvPowerSeries σ κ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (solveCoreC3Comp e D f) =
      if ∑ s, m s * e s = D then MvPowerSeries.coeff m f else 0 := rfl

private theorem solveCoreC3_comp_self {e : σ → ℕ} {D : ℕ} {f : MvPowerSeries σ κ}
    (hf : solveCoreHom e D f) : solveCoreC3Comp e D f = f := by
  ext m
  rw [solveCoreC3_coeff_comp]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hf m (Ne.symm hne))

private theorem solveCoreC3_hom_comp (e : σ → ℕ) (D : ℕ) (f : MvPowerSeries σ κ) :
    solveCoreHom e D (solveCoreC3Comp e D f) := by
  intro m hm
  rw [solveCoreC3_coeff_comp] at hm
  by_contra h
  exact hm (if_neg h)

private theorem solveCoreC3_comp_mul {e : σ → ℕ} {d : ℕ} {Y : MvPowerSeries σ κ}
    (hY : solveCoreHom e d Y) (D : ℕ) (a : MvPowerSeries σ κ) :
    solveCoreC3Comp e D (a * Y) = if d ≤ D then solveCoreC3Comp e (D - d) a * Y else 0 := by
  classical
  ext m
  rw [solveCoreC3_coeff_comp]
  by_cases hd : d ≤ D
  · rw [if_pos hd, MvPowerSeries.coeff_mul]
    by_cases hm : ∑ s, m s * e s = D
    · rw [if_pos hm, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      rw [solveCoreC3_coeff_comp]
      by_cases hq : MvPowerSeries.coeff pq.2 Y = 0
      · simp [hq]
      · have hdq := hY pq.2 hq
        have hadd := solveCoreC3_deg_add e hpq
        rw [if_pos (by omega)]
    · rw [if_neg hm]
      refine (Finset.sum_eq_zero fun pq hpq => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      rw [solveCoreC3_coeff_comp]
      by_cases hq : MvPowerSeries.coeff pq.2 Y = 0
      · simp [hq]
      · have hdq := hY pq.2 hq
        have hadd := solveCoreC3_deg_add e hpq
        rw [if_neg (by omega), zero_mul]
  · rw [if_neg hd, MvPowerSeries.coeff_zero]
    split_ifs with hm
    · rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      by_cases hq : MvPowerSeries.coeff pq.2 Y = 0
      · simp [hq]
      · have hdq := hY pq.2 hq
        have hadd := solveCoreC3_deg_add e hpq
        omega
    · rfl

theorem solveCore_decompose (e : σ → ℕ) (N : ℕ) (hN : 0 < N) (C : Centre σ κ)
    (hY : ∀ s, solveCoreHom e (e s) (C.Y s)) (hW : ∀ s, (N : ℝ) * C.w s ≤ e s) (l : ℕ)
    {G : MvPowerSeries σ κ} (hG : G ∈ C.ideal l) (hGh : solveCoreHom e (l * N) G) :
    ∃ (t : Finset (σ →₀ ℕ)) (r : (σ →₀ ℕ) → MvPowerSeries σ κ),
      G = ∑ b ∈ t, r b * familyMonomial C.Y b ∧
        ∀ b ∈ t, ∑ s, b s * e s = l * N ∧ (∀ s, b s ≠ 0 → (e s : ℝ) = N * C.w s) ∧
          solveCoreHom e 0 (r b) := by
  classical
  have hnn : ∀ s, (0 : ℝ) ≤ (e s : ℝ) - N * C.w s := fun s => by linarith [hW s]
  have hge : ∀ b : σ →₀ ℕ, (l : ℝ) ≤ exponentWeight C.w b → l * N ≤ ∑ s, b s * e s := by
    intro b hb
    have h1 : (N : ℝ) * exponentWeight C.w b ≤ ∑ s, (b s : ℝ) * e s := by
      unfold exponentWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hb0 : (0 : ℝ) ≤ b s := Nat.cast_nonneg _
      nlinarith [hW s]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : ((l * N : ℕ) : ℝ) ≤ ((∑ s, b s * e s : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h2
  have heq : ∀ b : σ →₀ ℕ, (l : ℝ) ≤ exponentWeight C.w b → ∑ s, b s * e s = l * N →
      ∀ s, b s ≠ 0 → (e s : ℝ) = N * C.w s := by
    intro b hb hbe s hs
    have hc : ((∑ s, b s * e s : ℕ) : ℝ) = ((l * N : ℕ) : ℝ) := by rw [hbe]
    push_cast at hc
    have h1 : ∑ s, (b s : ℝ) * ((e s : ℝ) - N * C.w s) =
        ∑ s, (b s : ℝ) * e s - N * exponentWeight C.w b := by
      unfold exponentWeight
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hpos : ∀ s ∈ (Finset.univ : Finset σ), (0 : ℝ) ≤ (b s : ℝ) * ((e s : ℝ) - N * C.w s) :=
      fun s _ => mul_nonneg (Nat.cast_nonneg _) (hnn s)
    have h2 : (0 : ℝ) ≤ ∑ s, (b s : ℝ) * ((e s : ℝ) - N * C.w s) := Finset.sum_nonneg hpos
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsum : ∑ s, (b s : ℝ) * ((e s : ℝ) - N * C.w s) = 0 := by
      refine le_antisymm ?_ h2
      rw [h1, hc]
      nlinarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 hsum s (Finset.mem_univ s)
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd (by exact_mod_cast h : b s = 0) hs
    · linarith
  have hG' : G ∈ Submodule.span (MvPowerSeries σ κ)
      (familyMonomial C.Y '' {b | ((l : ℕ) : ℝ) ≤ exponentWeight C.w b}) := hG
  obtain ⟨c, hc, hcG⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hG'
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcG
  have hcw : ∀ b ∈ c.support, ((l : ℕ) : ℝ) ≤ exponentWeight C.w b := fun b hb => (Finsupp.mem_supported _ _).1 hc hb
  refine ⟨c.support.filter fun b => ∑ s, b s * e s = l * N,
    fun b => solveCoreC3Comp e 0 (c b), ?_, ?_⟩
  · calc G = solveCoreC3Comp e (l * N) G := (solveCoreC3_comp_self hGh).symm
      _ = ∑ b ∈ c.support, solveCoreC3Comp e (l * N) (c b * familyMonomial C.Y b) := by
        rw [← hcG, map_sum]
        rfl
      _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbge := hge b (hcw b hb)
        rw [solveCoreC3_comp_mul (solveCoreC3_hom_familyMonomial hY b)]
        by_cases hbe : ∑ s, b s * e s = l * N
        · rw [if_pos hbe.le, if_pos hbe, hbe, Nat.sub_self]
        · rw [if_neg (by omega), if_neg hbe]
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨hb.2, heq b (hcw b hb.1) hb.2, solveCoreC3_hom_comp e 0 (c b)⟩

theorem solveCore_rename_killCompl {υ : Type*} (ι : υ ↪ σ) (e : σ → ℕ)
    (he : ∀ s, e s = 0 → s ∈ Set.range ι) {r : MvPowerSeries σ κ} (hr : solveCoreHom e 0 r) :
    MvPowerSeries.rename ι (MvPowerSeries.killCompl (R := κ) ι r) = r := by
  classical
  ext m
  by_cases hm : m ∈ Set.range (Finsupp.embDomain ι)
  · obtain ⟨x, rfl⟩ := hm
    rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_killCompl]
  · have h0 : MvPowerSeries.coeff m r = 0 := by
      by_contra hne
      apply hm
      rw [Finsupp.mem_range_embDomain_iff]
      intro s hs
      apply he
      have hs' : m s ≠ 0 := Finsupp.mem_support_iff.1 hs
      have hz := (Finset.sum_eq_zero_iff.1 (hr m hne)) s (Finset.mem_univ s)
      rcases Nat.mul_eq_zero.1 hz with h | h
      · exact absurd h hs'
      · exact h
    rw [h0, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨x, hx⟩
    exact hm ⟨x, by rw [Finsupp.embDomain_eq_mapDomain]; exact hx⟩

end Decompose

section Params

variable {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Field κ]

private theorem solveCoreC3_kill_coeff {g : MvPowerSeries ((α ⊕ β) ⊕ γ) κ}
    (hg : MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : α ⊕ β ↪ (α ⊕ β) ⊕ γ) g = 0) :
    MvPowerSeries.constantCoeff g = 0 ∧
      ∀ t : α ⊕ β, MvPowerSeries.coeff (Finsupp.single (Sum.inl t) 1) g = 0 := by
  have hc : ∀ x : α ⊕ β →₀ ℕ,
      MvPowerSeries.coeff (Finsupp.embDomain Function.Embedding.inl x) g = 0 := by
    intro x
    rw [← MvPowerSeries.coeff_killCompl, hg, map_zero]
  refine ⟨?_, fun t => ?_⟩
  · simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hc 0
  · simpa [Finsupp.embDomain_single] using hc (Finsupp.single t 1)

private theorem solveCoreC3_linearPart_add {S : Type*} (a b : MvPowerSeries S κ) :
    linearPart (a + b) = linearPart a + linearPart b := by
  funext t
  simp [linearPart]

theorem solveCore_isParameters (h : α → MvPowerSeries ((α ⊕ β) ⊕ γ) κ)
    (hh : ∀ j, MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : α ⊕ β ↪ (α ⊕ β) ⊕ γ) (h j) = 0) :
    IsParameters (Sum.elim (Sum.elim (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
      (fun k => MvPowerSeries.X (Sum.inl (Sum.inr k)))) (fun i => MvPowerSeries.X (Sum.inr i))) := by
  classical
  have hs := fun j => solveCoreC3_kill_coeff (hh j)
  refine ⟨?_, ?_⟩
  · rintro ((j | k) | i) <;>
      simp [mem_seriesMaximalIdeal, (hs _).1]
  · have hv1 : ∀ (s : (α ⊕ β) ⊕ γ) (t : α ⊕ β),
        linearPart (Sum.elim (Sum.elim (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
          (fun k => MvPowerSeries.X (Sum.inl (Sum.inr k)))) (fun i => MvPowerSeries.X (Sum.inr i)) s)
          (Sum.inl t) = if Sum.inl t = s then 1 else 0 := by
      rintro ((j | k) | i) t
      · simp only [Sum.elim_inl, solveCoreC3_linearPart_add, Pi.add_apply, linearPart_X,
          Pi.single_apply]
        rw [show linearPart (h j) (Sum.inl t) = 0 from (hs j).2 t, add_zero]
      · simp only [Sum.elim_inl, Sum.elim_inr, linearPart_X, Pi.single_apply]
      · simp only [Sum.elim_inr, linearPart_X, Pi.single_apply]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hA : ∀ t : α ⊕ β, g (Sum.inl t) = 0 := by
      intro t
      have h1 := congrFun hg (Sum.inl t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hv1] at h1
      simpa using h1
    rintro (t | i)
    · exact hA t
    · have h1 := congrFun hg (Sum.inr i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Fintype.sum_sum_type] at h1
      simpa [hA, linearPart_X, Pi.single_apply] using h1

end Params

end LargeCharacteristic.Mixed

end
