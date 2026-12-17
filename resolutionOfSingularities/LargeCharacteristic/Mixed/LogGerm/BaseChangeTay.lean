import LargeCharacteristic.Invariant.TaySplit
import LargeCharacteristic.Invariant.TayMap
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Mixed.LogGerm.Graded
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.ClassDD

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Mixed

section TayExt

theorem logBaseChangeTay_split_bijective (V ζ K : Type*) [CommRing K] :
    Function.Bijective (riTaySplit V ζ K) := by
  constructor
  · intro f g h
    ext x
    have h1 := congrArg (fun F => MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp x).2
      (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp x).1 F)) h
    simpa only [riTaySplit_coeff, Prod.mk.eta, AddEquiv.symm_apply_apply] using h1
  · intro F
    refine ⟨(fun x => MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp x).2
      (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp x).1 F) : MvPowerSeries (V ⊕ ζ) K), ?_⟩
    ext bz bv
    change MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv))).2
      (MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv))).1 F) = _
    rw [AddEquiv.apply_symm_apply]

def logBaseChangeTay_splitEquiv (V ζ K : Type*) [CommRing K] :
    MvPowerSeries (V ⊕ ζ) K ≃+* MvPowerSeries V (MvPowerSeries ζ K) :=
  RingEquiv.ofBijective (riTaySplit V ζ K) (logBaseChangeTay_split_bijective V ζ K)

theorem logBaseChangeTay_splitEquiv_toRingHom (V ζ K : Type*) [CommRing K] :
    (logBaseChangeTay_splitEquiv V ζ K).toRingHom = riTaySplit V ζ K := rfl

theorem logBaseChangeTay_splitEquiv_apply (V ζ K : Type*) [CommRing K]
    (g : MvPowerSeries (V ⊕ ζ) K) :
    logBaseChangeTay_splitEquiv V ζ K g = riTaySplit V ζ K g := rfl

variable {p : ℕ} {k k' : Type*} [Field k] [Field k'] {ι ζ σ' : Type*} {j : k →+* k'}
  {b : ι → k} {s : Set ι}

def logBaseChangeTay_tayExt
    (θ₀ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k') (V : Type*) :
    MvPowerSeries (V ⊕ ζ) k →+* MvPowerSeries ((V ⊕ ζ) ⊕ (s ⊕ σ')) k' :=
  (MvPowerSeries.rename (R := k')
      (⇑(Equiv.sumAssoc V ζ (s ⊕ σ')).symm.toEmbedding)).toRingHom.comp
    ((logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm.toRingHom.comp
      ((MvPowerSeries.map θ₀).comp (riTaySplit V ζ k)))

theorem logBaseChangeTay_isTayMap
    {θ₀ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'} (h : IsTayMap p j b s θ₀)
    (V : Type*) : IsTayMap p j b s (logBaseChangeTay_tayExt θ₀ V) := by
  have hsym : ∀ (g : MvPowerSeries (V ⊕ (ζ ⊕ (s ⊕ σ'))) k'),
      (logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm
        (riTaySplit V (ζ ⊕ (s ⊕ σ')) k' g) = g := fun g =>
    (logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm_apply_apply g
  obtain ⟨T, hT, hθC⟩ := h.exists_taylor
  refine ⟨h.isPBasis, h.isPIndependent_compl, fun z => ?_, ?_⟩
  · rcases z with v | z
    · show MvPowerSeries.rename _ ((logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm
        (MvPowerSeries.map θ₀ (riTaySplit V ζ k (MvPowerSeries.X (Sum.inl v))))) = _
      rw [riTaySplit_X_inl, MvPowerSeries.map_X, ← riTaySplit_X_inl (ϑ := ζ ⊕ (s ⊕ σ')) (K := k'),
        hsym, MvPowerSeries.rename_X]
      rfl
    · show MvPowerSeries.rename _ ((logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm
        (MvPowerSeries.map θ₀ (riTaySplit V ζ k (MvPowerSeries.X (Sum.inr z))))) = _
      rw [riTaySplit_X_inr, MvPowerSeries.map_C, h.apply_X,
        ← riTaySplit_X_inr (ζ := V) (K := k'), hsym, MvPowerSeries.rename_X]
      rfl
  · refine ⟨((MvPowerSeries.rename (R := k)
        (⇑(Equiv.sumAssoc V ζ (s ⊕ σ')).symm.toEmbedding)).toRingHom.comp
        (MvPowerSeries.rename (R := k)
          (⇑(Function.Embedding.inr : ζ ⊕ (s ⊕ σ') ↪ V ⊕ (ζ ⊕ (s ⊕ σ'))))).toRingHom).comp T,
      ⟨fun x => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun c => ?_⟩
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.constantCoeff_rename]
      exact hT.constantCoeff_apply x
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hT.apply_of_mem i hi, map_add, map_add, MvPowerSeries.rename_C,
        MvPowerSeries.rename_C, MvPowerSeries.rename_X, MvPowerSeries.rename_X]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hT.apply_of_not_mem i hi, MvPowerSeries.rename_C, MvPowerSeries.rename_C]
    · show MvPowerSeries.rename _ ((logBaseChangeTay_splitEquiv V (ζ ⊕ (s ⊕ σ')) k').symm
        (MvPowerSeries.map θ₀ (riTaySplit V ζ k (MvPowerSeries.C c)))) = _
      rw [riTaySplit_C, MvPowerSeries.map_C, hθC c,
        ← riTaySplit_rename_inr (ζ := V) (ϑ := ζ ⊕ (s ⊕ σ')) (K := k'), hsym]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.rename_map]

end TayExt

section SystemInv

theorem logBaseChangeTay_systemInv_eq {N : ℕ} (g : Gauge N) {A : Type u} [CommRing A]
    {σ ι : Type} (f : MonicSystem (MvPowerSeries σ A) ι) (κ : Type u) [Field κ] (τ : Type)
    [Fintype τ] (Φ : MvPowerSeries σ A ≃+* MvPowerSeries τ κ) :
    logSystemInv g f = (f.map Φ.toRingHom).inv g := by
  apply le_antisymm
  · exact iInf_le_of_le κ (iInf_le_of_le inferInstance (iInf_le_of_le τ
      (iInf_le_of_le inferInstance (iInf_le _ Φ))))
  · refine le_iInf fun κ' => le_iInf fun hκ' => le_iInf fun τ' => le_iInf fun hτ' =>
      le_iInf fun Φ' => ?_
    let α : MvPowerSeries τ κ ≃+* MvPowerSeries τ' κ' := Φ.symm.trans Φ'
    have hcard : Fintype.card τ = Fintype.card τ' := by
      have h1 := ringKrullDim_eq_of_ringEquiv α
      rw [LargeCharacteristic.ringKrullDim_mvPowerSeries,
        LargeCharacteristic.ringKrullDim_mvPowerSeries] at h1
      exact_mod_cast h1
    have e : τ ≃ τ' := Fintype.equivOfCardEq hcard
    have hmap : f.map Φ'.toRingHom = (f.map Φ.toRingHom).map α.toRingHom := by
      rw [MonicSystem.map_map]
      congr 1
      ext x
      simp [α]
    rw [hmap, MonicSystem.inv_map_ringEquiv (f.map Φ.toRingHom) α e g]

end SystemInv

section Cohen

open IsLocalRing

theorem logBaseChangeTay_cohen {p : ℕ} {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Fact p.Prime] [CharP A p]
    [CharP (ResidueField A) p] {n : ℕ} (hn : ringKrullDim A = n) (t : Fin n → A)
    (ht : Ideal.span (Set.range t) = maximalIdeal A) {ιB : Type*} {B : ιB → ResidueField A}
    (hB : IsPBasis p B) (b' : ιB → A) (hb' : ∀ i, residue A (b' i) = B i) :
    ∃ φ : MvPowerSeries (Fin n) (ResidueField A) →+* A, Function.Bijective φ ∧
      IsReductionProjection A φ ∧ (∀ i, φ (MvPowerSeries.C (B i)) = b' i) ∧
      (∀ i, φ (MvPowerSeries.X i) = t i) ∧ (∀ c, residue A (φ (MvPowerSeries.C c)) = c) := by
  obtain ⟨ι, ⟨hι, hιB⟩, -⟩ := coefficientField_existsUnique hB b' hb'
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal A) t
    (fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hbij := cohen_bijective ι hι hn t ht Φ hΦC hΦX
  have hΦC' : ∀ c, Φ (MvPowerSeries.C c) = ι c := fun c => by rw [← hΦC]; rfl
  have hloc : IsLocalHom Φ := ⟨fun a ha => by
    have h1 := ha.map (RingEquiv.ofBijective Φ hbij).symm.toRingHom
    have h2 : (RingEquiv.ofBijective Φ hbij).symm.toRingHom (Φ a) = a :=
      (RingEquiv.ofBijective Φ hbij).symm_apply_apply a
    rwa [h2] at h1⟩
  refine ⟨Φ, hbij, ⟨⟨hbij.1, hloc, fun c => by rw [hΦC', hι], RingHom.Finite.of_surjective Φ hbij.2⟩,
    ⟨0, ?_⟩⟩, fun i => by rw [hΦC', hιB], hΦX, fun c => by rw [hΦC', hι]⟩
  rw [zero_add, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top, projectionIdeal]
  have hfun : (fun i => Φ (MvPowerSeries.X i)) = t := funext hΦX
  rw [hfun, ht]

theorem logBaseChangeTay_isClassDD {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Infinite (ResidueField A)] {n : ℕ}
    (φ : MvPowerSeries (Fin n) (ResidueField A) →+* A) (hφ : Function.Bijective φ)
    (hproj : IsProjection A φ) : IsClassDD A := by
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨n, φ, hproj, fun v d h => ?_⟩⟩
  obtain ⟨w, rfl⟩ := hφ.2 d
  rw [← map_mul] at h
  have h1 : v * w = 0 := hφ.1 (by rw [h, map_zero])
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (by rw [h2, map_zero])

end Cohen

section BaseChangeInv

open scoped ENNReal

def logBaseChangeTay_mapEquiv (V : Type*) {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : MvPowerSeries V R ≃+* MvPowerSeries V S :=
  RingEquiv.ofRingHom (MvPowerSeries.map e.toRingHom) (MvPowerSeries.map e.symm.toRingHom)
    (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)
    (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)

theorem logBaseChangeTay_mapEquiv_apply (V : Type*) {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S) (F : MvPowerSeries V R) :
    logBaseChangeTay_mapEquiv V e F = MvPowerSeries.map e.toRingHom F := rfl

theorem logBaseChangeTay_riTaySplit_map (V ζ : Type*) {K L : Type*} [CommRing K]
    [CommRing L] (f : K →+* L) (g : MvPowerSeries (V ⊕ ζ) K) :
    riTaySplit V ζ L (MvPowerSeries.map f g) =
      MvPowerSeries.map (MvPowerSeries.map f) (riTaySplit V ζ K g) := by
  ext bz bv
  rw [riTaySplit_coeff, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map,
    riTaySplit_coeff]

theorem logBaseChangeTay_systemInv_tay {p : ℕ} [Fact p.Prime] {κ₁ κ₂ A₁ A₂ : Type u}
    [Field κ₁] [Field κ₂] [CharP κ₁ p] [CharP κ₂ p] [CommRing A₁] [CommRing A₂] [Nontrivial A₂]
    (θA : A₁ →+* A₂)
    {n e : ℕ} {ιB : Type*} {b : ιB → κ₁} {s : Set ιB} [Fintype s] {j : κ₁ →+* κ₂}
    {θ₀ : MvPowerSeries (Fin n) κ₁ →+* MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) κ₂}
    (hθ : IsTayMap p j b s θ₀) (φ₁ : MvPowerSeries (Fin n) κ₁ →+* A₁) (hφ₁ : Function.Bijective φ₁)
    (φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) κ₂ →+* A₂) (hφ₂ : Function.Bijective φ₂)
    (hsq : φ₂.comp θ₀ = θA.comp φ₁) {N : ℕ} [NeZero N] (g : Gauge N) (hg : g.Good p)
    {V ι : Type} [Fintype V] [Finite ι] (hV : Fintype.card V + n ≤ N)
    (hcard : Fintype.card V + n + (Fintype.card s + e) + 1 ≤ N)
    (F : MonicSystem (MvPowerSeries V A₁) ι) :
    logSystemInv g (F.map (MvPowerSeries.map θA)) = logSystemInv g F := by
  classical
  let e₁ := (RingEquiv.ofBijective φ₁ hφ₁).symm
  let e₂ := (RingEquiv.ofBijective φ₂ hφ₂).symm
  let Λ₁ : MvPowerSeries V A₁ ≃+* MvPowerSeries (V ⊕ Fin n) κ₁ :=
    (logBaseChangeTay_mapEquiv V e₁).trans (logBaseChangeTay_splitEquiv V (Fin n) κ₁).symm
  let Λ₂ : MvPowerSeries V A₂ ≃+* MvPowerSeries ((V ⊕ Fin n) ⊕ (s ⊕ Fin e)) κ₂ :=
    ((logBaseChangeTay_mapEquiv V e₂).trans
      (logBaseChangeTay_splitEquiv V (Fin n ⊕ (s ⊕ Fin e)) κ₂).symm).trans
      (MvPowerSeries.renameEquiv κ₂ (Equiv.sumAssoc V (Fin n) (s ⊕ Fin e)).symm).toRingEquiv
  let ρ : (V ⊕ Fin n) ⊕ (s ⊕ Fin e) ≃ (V ⊕ Fin n) ⊕ (Fin (Fintype.card s) ⊕ Fin e) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Fintype.equivFin s) (Equiv.refl _))
  let Rρ := (MvPowerSeries.renameEquiv κ₂ ρ).toRingEquiv
  have hsq' : e₂.toRingHom.comp θA = θ₀.comp e₁.toRingHom := by
    refine RingHom.ext fun a => (RingEquiv.ofBijective φ₂ hφ₂).injective ?_
    show φ₂ (e₂ (θA a)) = φ₂ (θ₀ (e₁ a))
    have h1 : φ₂ (e₂ (θA a)) = θA a := (RingEquiv.ofBijective φ₂ hφ₂).apply_symm_apply _
    have h2 : φ₂ (θ₀ (e₁ a)) = θA (φ₁ (e₁ a)) := RingHom.congr_fun hsq _
    have h3 : φ₁ (e₁ a) = a := (RingEquiv.ofBijective φ₁ hφ₁).apply_symm_apply _
    rw [h1, h2, h3]
  have hkey : Λ₂.toRingHom.comp (MvPowerSeries.map θA) =
      (logBaseChangeTay_tayExt θ₀ V).comp Λ₁.toRingHom := by
    refine RingHom.ext fun x => ?_
    show MvPowerSeries.renameEquiv κ₂ _ ((logBaseChangeTay_splitEquiv V _ κ₂).symm
        (MvPowerSeries.map e₂.toRingHom (MvPowerSeries.map θA x))) =
      MvPowerSeries.rename _ ((logBaseChangeTay_splitEquiv V _ κ₂).symm
        (MvPowerSeries.map θ₀ (riTaySplit V (Fin n) κ₁
          ((logBaseChangeTay_splitEquiv V (Fin n) κ₁).symm
            (MvPowerSeries.map e₁.toRingHom x)))))
    rw [← logBaseChangeTay_splitEquiv_apply V (Fin n) κ₁, RingEquiv.apply_symm_apply]
    have h4 : MvPowerSeries.map e₂.toRingHom (MvPowerSeries.map θA x) =
        MvPowerSeries.map θ₀ (MvPowerSeries.map e₁.toRingHom x) := by
      rw [← RingHom.comp_apply, ← MvPowerSeries.map_comp, hsq', MvPowerSeries.map_comp,
        RingHom.comp_apply]
    rw [h4]
    rfl
  rw [logBaseChangeTay_systemInv_eq g _ κ₂ _ (Λ₂.trans Rρ),
    logBaseChangeTay_systemInv_eq g F κ₁ _ Λ₁, MonicSystem.map_map]
  have hkey' : (Λ₂.trans Rρ).toRingHom.comp (MvPowerSeries.map θA) =
      Rρ.toRingHom.comp ((logBaseChangeTay_tayExt θ₀ V).comp Λ₁.toRingHom) := by
    rw [← hkey]
    rfl
  rw [hkey', ← MonicSystem.map_map, ← MonicSystem.map_map,
    MonicSystem.inv_map_ringEquiv _ Rρ ρ g]
  exact MonicSystem.inv_map_of_isTayMap (F.map Λ₁.toRingHom) g hg
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hV)
    (logBaseChangeTay_isTayMap hθ V)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)

theorem logBaseChangeTay_systemInv_sep {p : ℕ} [Fact p.Prime] {κ₁ κ₂ A₁ A₂ : Type u}
    [Field κ₁] [Field κ₂] [CharP κ₁ p] [CharP κ₂ p] [CommRing A₁] [CommRing A₂] [Nontrivial A₂]
    (θA : A₁ →+* A₂)
    {n : ℕ} {j : κ₁ →+* κ₂} (hj : IsPSeparable p j) (φ₁ : MvPowerSeries (Fin n) κ₁ →+* A₁)
    (hφ₁ : Function.Bijective φ₁) (φ₂ : MvPowerSeries (Fin n) κ₂ →+* A₂)
    (hφ₂ : Function.Bijective φ₂) (hsq : φ₂.comp (MvPowerSeries.map j) = θA.comp φ₁) {N : ℕ}
    [NeZero N] (g : Gauge N) (hg : g.Good p) {V ι : Type} [Fintype V] [Finite ι]
    (hV : Fintype.card V + n ≤ N) (F : MonicSystem (MvPowerSeries V A₁) ι) :
    logSystemInv g (F.map (MvPowerSeries.map θA)) = logSystemInv g F := by
  classical
  let e₁ := (RingEquiv.ofBijective φ₁ hφ₁).symm
  let e₂ := (RingEquiv.ofBijective φ₂ hφ₂).symm
  let Λ₁ : MvPowerSeries V A₁ ≃+* MvPowerSeries (V ⊕ Fin n) κ₁ :=
    (logBaseChangeTay_mapEquiv V e₁).trans (logBaseChangeTay_splitEquiv V (Fin n) κ₁).symm
  let Λ₂ : MvPowerSeries V A₂ ≃+* MvPowerSeries (V ⊕ Fin n) κ₂ :=
    (logBaseChangeTay_mapEquiv V e₂).trans (logBaseChangeTay_splitEquiv V (Fin n) κ₂).symm
  have hsq' : e₂.toRingHom.comp θA = (MvPowerSeries.map j).comp e₁.toRingHom := by
    refine RingHom.ext fun a => (RingEquiv.ofBijective φ₂ hφ₂).injective ?_
    show φ₂ (e₂ (θA a)) = φ₂ (MvPowerSeries.map j (e₁ a))
    have h1 : φ₂ (e₂ (θA a)) = θA a := (RingEquiv.ofBijective φ₂ hφ₂).apply_symm_apply _
    have h2 : φ₂ (MvPowerSeries.map j (e₁ a)) = θA (φ₁ (e₁ a)) := RingHom.congr_fun hsq _
    have h3 : φ₁ (e₁ a) = a := (RingEquiv.ofBijective φ₁ hφ₁).apply_symm_apply _
    rw [h1, h2, h3]
  have hkey : Λ₂.toRingHom.comp (MvPowerSeries.map θA) =
      (MvPowerSeries.map (σ := V ⊕ Fin n) j).comp Λ₁.toRingHom := by
    refine RingHom.ext fun x => (logBaseChangeTay_splitEquiv V (Fin n) κ₂).injective ?_
    show logBaseChangeTay_splitEquiv V (Fin n) κ₂
        ((logBaseChangeTay_splitEquiv V (Fin n) κ₂).symm
          (MvPowerSeries.map e₂.toRingHom (MvPowerSeries.map θA x))) =
      riTaySplit V (Fin n) κ₂ (MvPowerSeries.map j
        ((logBaseChangeTay_splitEquiv V (Fin n) κ₁).symm (MvPowerSeries.map e₁.toRingHom x)))
    rw [RingEquiv.apply_symm_apply, logBaseChangeTay_riTaySplit_map,
      ← logBaseChangeTay_splitEquiv_apply V (Fin n) κ₁, RingEquiv.apply_symm_apply,
      ← RingHom.comp_apply, ← MvPowerSeries.map_comp, hsq', MvPowerSeries.map_comp,
      RingHom.comp_apply]
  rw [logBaseChangeTay_systemInv_eq g _ κ₂ _ Λ₂, logBaseChangeTay_systemInv_eq g F κ₁ _ Λ₁,
    MonicSystem.map_map, hkey, ← MonicSystem.map_map]
  exact MonicSystem.inv_map_of_isPSeparable (F.map Λ₁.toRingHom) g hg
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hV) j hj

theorem logBaseChangeTay_systemInv_mapEquiv {N : ℕ} (g : Gauge N) {A A' : Type u}
    [CommRing A] [CommRing A'] [Nontrivial A'] (e : A ≃+* A') {σ ι : Type}
    (G : MonicSystem (MvPowerSeries σ A) ι) :
    logSystemInv g (G.map (MvPowerSeries.map e.toRingHom)) = logSystemInv g G := by
  apply le_antisymm
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ =>
      le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le ((logBaseChangeTay_mapEquiv σ e).symm.trans Φ) (le_of_eq ?_)))))
    have h1 : ((logBaseChangeTay_mapEquiv σ e).symm.trans Φ).toRingHom.comp
        (MvPowerSeries.map e.toRingHom) = Φ.toRingHom := RingHom.ext fun x => by
      show Φ ((logBaseChangeTay_mapEquiv σ e).symm (MvPowerSeries.map e.toRingHom x)) = Φ x
      rw [← logBaseChangeTay_mapEquiv_apply, RingEquiv.symm_apply_apply]
    rw [MonicSystem.map_map, h1]
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ =>
      le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le ((logBaseChangeTay_mapEquiv σ e).trans Φ) (le_of_eq ?_)))))
    rw [MonicSystem.map_map]
    rfl

theorem logBaseChangeTay_combination_map {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') {p : ℕ} (hp : p ≠ 0) {ι : Type*} (b : ι → R) (a : (ι →₀ ℕ) →₀ R) :
    e (PBasis.combination p b a) =
      PBasis.combination p (fun i => e (b i)) (a.mapRange e (map_zero e)) := by
  unfold PBasis.combination PBasis.monomial
  rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp]), map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_pow, map_finsuppProd]
  simp [map_pow]

theorem logBaseChangeTay_isPBasis_of_bijective {R R' : Type*} [CommRing R] [CommRing R']
    {p : ℕ} [Fact p.Prime] {ι : Type*} {b : ι → R} (hb : IsPBasis p b) (φ : R →+* R')
    (hφ : Function.Bijective φ) : IsPBasis p (fun i => φ (b i)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e := RingEquiv.ofBijective φ hφ
  show IsPBasis p (fun i => e (b i))
  refine ⟨fun a' ha' h0 => ?_, fun x' => ?_⟩
  · set a : (ι →₀ ℕ) →₀ R := a'.mapRange e.symm (map_zero _) with ha
    have hsupp : a.support = a'.support :=
      Finsupp.support_mapRange_of_injective (map_zero _) _ e.symm.injective
    have hcomb : PBasis.combination p b a = 0 := by
      apply e.injective
      rw [map_zero, logBaseChangeTay_combination_map e hp b a]
      convert h0 using 2
      ext μ
      simp [ha]
    have ha0 := hb.isPIndependent a (fun μ hμ => ha' μ (hsupp ▸ hμ)) hcomb
    ext μ
    have := congrArg (fun f => e (f μ)) ha0
    simpa [ha] using this
  · obtain ⟨a, ha, hx⟩ := hb.isPGenerating (e.symm x')
    refine ⟨a.mapRange e (map_zero _), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have := logBaseChangeTay_combination_map e hp b a
    rw [hx, RingEquiv.apply_symm_apply] at this
    exact this.symm

end BaseChangeInv

end LargeCharacteristic.Mixed
