import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.Mixed.LogGerm.BaseChangeQuot
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.Nil
import LargeCharacteristic.Mixed.LogGerm.StratumInv

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section BaseChangeStratum

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s : ℕ}

private theorem logBaseChangeStratum_ringChar_eq {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    ringChar (ResidueField B) = ringChar (ResidueField A) := by
  have := charP_of_injective_ringHom (ResidueField.map f).injective (ringChar (ResidueField A))
  exact ringChar.eq (ResidueField B) _

private theorem logBaseChangeStratum_radical_le {D : Type*} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    (he : ∀ j, e j ∈ maximalIdeal D) :
    (Ideal.span (Set.range e)).radical ≤ maximalIdeal D :=
  ((maximalIdeal.isMaximal D).isPrime.radical_le_iff).2
    (Ideal.span_le.2 (Set.range_subset_iff.2 he))

private theorem logBaseChangeStratum_p_mem {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) :
    ((ringChar (ResidueField D) : ℕ) : D) ∈ (Ideal.span (Set.range e)).radical := by
  rcases hD.vertical with h | ⟨hs, h⟩
  · rw [h]; exact Ideal.zero_mem _
  · refine Ideal.le_radical ?_
    have hj : ((ringChar (ResidueField D) : ℕ) : D) ∈ Ideal.span {e ⟨0, hs⟩} := h ⟨0, hs⟩
    have hle : Ideal.span {e ⟨0, hs⟩} ≤ Ideal.span (Set.range e) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (f := e) ⟨0, hs⟩))
    exact hle hj

private theorem logBaseChangeStratum_dim_lt {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) (I : Ideal D) :
    ringKrullDim (D ⧸ I) < ((N₀ : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨n, hn, hdim, -⟩ := hD.equidimensional
  refine lt_of_le_of_lt (ringKrullDim_quotient_le I) ?_
  rw [hdim]
  exact WithBot.coe_lt_coe.2 (by exact_mod_cast (show n < N₀ by omega))

private theorem logBaseChangeStratum_map_span {s : ℕ} (ρ : O₁ →+* O₂) {ι₁ : O₁ →+* D₁} {ι₂ : O₂ →+* D₂}
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) (e : Fin s → O₁) :
    (Ideal.span (Set.range fun j => ι₁ (e j))).map θ =
      Ideal.span (Set.range fun j => ι₂ (ρ (e j))) := by
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun j => ?_
  rw [← RingHom.comp_apply θ ι₁, hθ, RingHom.comp_apply]

private theorem logBaseChangeStratum_radical_map {s : ℕ} (ρ : O₁ →+* O₂) {ι₁ : O₁ →+* D₁} {ι₂ : O₂ →+* D₂}
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) (e : Fin s → O₁) :
    (((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ).radical =
      (Ideal.span (Set.range fun j => ι₂ (ρ (e j)))).radical := by
  rw [← logBaseChangeStratum_map_span ρ hθ e]
  refine le_antisymm ?_ (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
  calc (((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ).radical
      ≤ ((Ideal.span (Set.range fun j => ι₁ (e j))).map θ).radical.radical :=
        Ideal.radical_mono (Ideal.map_radical_le θ)
    _ = ((Ideal.span (Set.range fun j => ι₁ (e j))).map θ).radical := Ideal.radical_idem _

private theorem logBaseChangeStratum_core_fs [IsNoetherianRing D₁] [IsNoetherianRing D₂] {N₀ : ℕ} [NeZero N₀]
    (g : Gauge N₀) (ρ : O₁ →+* O₂) [IsLocalHom ρ]
    {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P))
    (J₂ : Ideal D₂) [IsLocalRing (D₂ ⧸ J₂)] (hrad : (P.map θ).radical = J₂)
    (hp : (ringChar (ResidueField O₁)).Prime)
    [CharP (ResidueField (D₁ ⧸ P)) (ringChar (ResidueField O₁))]
    (hgood : g.Good (ringChar (ResidueField O₁)))
    (hdim₁ : ringKrullDim (D₁ ⧸ P) < ((N₀ : ℕ∞) : WithBot ℕ∞))
    (hdim₂ : ringKrullDim (D₂ ⧸ P.map θ) < ((N₀ : ℕ∞) : WithBot ℕ∞)) :
    ClassDD.inv (D₂ ⧸ J₂) g = ClassDD.inv (D₁ ⧸ P) g := by
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  obtain ⟨hE, n, φ₁, sB, e', φ₂, θ₀, j, hφ₁, hφ₂, hs, hθ₀, hcomp, htr⟩ :=
    logBaseChangeQuot_fs ρ hι₁ hι₂ hflat hθ hS b hb d hd P hPm hpP hQ₁
  have hpE : (((ringChar (ResidueField O₁) : ℕ) : D₂ ⧸ P.map θ)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (P.map θ)), ← map_natCast θ,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem θ hpP
  have : CharP (ResidueField (D₂ ⧸ P.map θ)) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hp).2
      (by rw [← map_natCast (residue (D₂ ⧸ P.map θ)), hpE, map_zero])
  have hio := (LocalInvariant.io_eq_of_isTayMap hQ₁ hE g hgood hdim₁ hdim₂ _ hφ₁ hs hφ₂ hθ₀
    hcomp htr).1
  have hinvE : ClassDD.inv (D₂ ⧸ P.map θ) g = ClassDD.inv (D₁ ⧸ P) g :=
    congrArg (fun z => (ofLex z).2) hio
  have hnt : nilradical (D₂ ⧸ P.map θ) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (nilradical_le_prime _)
  have : Nontrivial ((D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ)) :=
    Ideal.Quotient.nontrivial_iff.mpr hnt
  have : IsLocalRing ((D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ)) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨-, hnil⟩ := logNil_inv hp hpE hE g
  have hnileq : nilradical (D₂ ⧸ P.map θ) = J₂.map (Ideal.Quotient.mk (P.map θ)) := by
    rw [← hrad, Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective
      (Ideal.mk_ker).le, Ideal.map_quotient_self]
    rfl
  have hle : P.map θ ≤ J₂ := hrad ▸ Ideal.le_radical
  let Ψ : (D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ) ≃+* D₂ ⧸ J₂ :=
    (Ideal.quotEquivOfEq hnileq).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
  rw [ClassDDTransport.inv_eq Ψ g, hnil, hinvE]

private theorem logBaseChangeStratum_core_sep [IsNoetherianRing D₁] [IsNoetherianRing D₂] {N₀ : ℕ} [NeZero N₀]
    (g : Gauge N₀) (ρ : O₁ →+* O₂) [IsLocalHom ρ]
    {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P))
    (J₂ : Ideal D₂) [IsLocalRing (D₂ ⧸ J₂)] (hrad : (P.map θ).radical = J₂)
    (hp : (ringChar (ResidueField O₁)).Prime)
    [CharP (ResidueField (D₁ ⧸ P)) (ringChar (ResidueField O₁))]
    (hgood : g.Good (ringChar (ResidueField O₁)))
    (hdim₁ : ringKrullDim (D₁ ⧸ P) < ((N₀ : ℕ∞) : WithBot ℕ∞))
    (hdim₂ : ringKrullDim (D₂ ⧸ P.map θ) < ((N₀ : ℕ∞) : WithBot ℕ∞)) :
    ClassDD.inv (D₂ ⧸ J₂) g = ClassDD.inv (D₁ ⧸ P) g := by
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  obtain ⟨hE, n, φ₁, φ₂, j, hφ₁, hφ₂, hjs, hcomp, htr⟩ :=
    logBaseChangeQuot_sep ρ hι₁ hι₂ hflat hθ hS hj hp P hPm hpP hQ₁
  have hpE : (((ringChar (ResidueField O₁) : ℕ) : D₂ ⧸ P.map θ)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (P.map θ)), ← map_natCast θ,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem θ hpP
  have : CharP (ResidueField (D₂ ⧸ P.map θ)) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hp).2
      (by rw [← map_natCast (residue (D₂ ⧸ P.map θ)), hpE, map_zero])
  have hio := (LocalInvariant.io_eq_of_isPSeparable hQ₁ hE g hgood hdim₁ hdim₂ _ hφ₁ hφ₂ hjs
    hcomp htr).1
  have hinvE : ClassDD.inv (D₂ ⧸ P.map θ) g = ClassDD.inv (D₁ ⧸ P) g :=
    congrArg (fun z => (ofLex z).2) hio
  have hnt : nilradical (D₂ ⧸ P.map θ) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (nilradical_le_prime _)
  have : Nontrivial ((D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ)) :=
    Ideal.Quotient.nontrivial_iff.mpr hnt
  have : IsLocalRing ((D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ)) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨-, hnil⟩ := logNil_inv hp hpE hE g
  have hnileq : nilradical (D₂ ⧸ P.map θ) = J₂.map (Ideal.Quotient.mk (P.map θ)) := by
    rw [← hrad, Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective
      (Ideal.mk_ker).le, Ideal.map_quotient_self]
    rfl
  have hle : P.map θ ≤ J₂ := hrad ▸ Ideal.le_radical
  let Ψ : (D₂ ⧸ P.map θ) ⧸ nilradical (D₂ ⧸ P.map θ) ≃+* D₂ ⧸ J₂ :=
    (Ideal.quotEquivOfEq hnileq).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
  rw [ClassDDTransport.inv_eq Ψ g, hnil, hinvE]

theorem logBaseChangeSteps_inv1_fs (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logInv1 D₂ (fun j => ι₂ (ρ (e j))) g = logInv1 D₁ (fun j => ι₁ (e j)) g := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  obtain ⟨hnt₁, hDD₁⟩ := logStratum_isClassDD hD₁
  obtain ⟨hnt₂, hDD₂⟩ := logStratum_isClassDD hD₂
  rw [logInv1, logInv1, dif_pos hnt₂, dif_pos hnt₁]
  have hpch : ringChar (ResidueField D₁) = ringChar (ResidueField O₁) :=
    logBaseChangeStratum_ringChar_eq ι₁
  have hrad := logBaseChangeStratum_radical_map ρ hθ e
  have hle : ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ ≤ maximalIdeal D₂ :=
    Ideal.le_radical.trans (hrad.le.trans (logBaseChangeStratum_radical_le hD₂.mem_maximalIdeal))
  have : Nontrivial (D₂ ⧸ ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  have : IsLocalRing (D₂ ⧸ ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (ResidueField (logStratum D₁ fun j => ι₁ (e j))) (ringChar (ResidueField O₁)) :=
    hpch ▸ logStratumInv_residue_charP hD₁
  exact logBaseChangeStratum_core_fs g ρ hι₁ hι₂ hflat hθ hS b hb d hd _
    (logBaseChangeStratum_radical_le hD₁.mem_maximalIdeal) (hpch ▸ logBaseChangeStratum_p_mem hD₁) hDD₁ _ hrad
    (hpch ▸ hD₁.prime_residueChar) (hg _ (hpch ▸ hD₁.le_residueChar))
    (logBaseChangeStratum_dim_lt hD₁ _) (logBaseChangeStratum_dim_lt hD₂ _)

theorem logBaseChangeSteps_inv1_sep (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logInv1 D₂ (fun j => ι₂ (ρ (e j))) g = logInv1 D₁ (fun j => ι₁ (e j)) g := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  obtain ⟨hnt₁, hDD₁⟩ := logStratum_isClassDD hD₁
  obtain ⟨hnt₂, hDD₂⟩ := logStratum_isClassDD hD₂
  rw [logInv1, logInv1, dif_pos hnt₂, dif_pos hnt₁]
  have hpch : ringChar (ResidueField D₁) = ringChar (ResidueField O₁) :=
    logBaseChangeStratum_ringChar_eq ι₁
  have hrad := logBaseChangeStratum_radical_map ρ hθ e
  have hle : ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ ≤ maximalIdeal D₂ :=
    Ideal.le_radical.trans (hrad.le.trans (logBaseChangeStratum_radical_le hD₂.mem_maximalIdeal))
  have : Nontrivial (D₂ ⧸ ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  have : IsLocalRing (D₂ ⧸ ((Ideal.span (Set.range fun j => ι₁ (e j))).radical).map θ) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (ResidueField (logStratum D₁ fun j => ι₁ (e j))) (ringChar (ResidueField O₁)) :=
    hpch ▸ logStratumInv_residue_charP hD₁
  exact logBaseChangeStratum_core_sep g ρ hι₁ hι₂ hflat hθ hS hj _
    (logBaseChangeStratum_radical_le hD₁.mem_maximalIdeal) (hpch ▸ logBaseChangeStratum_p_mem hD₁) hDD₁ _ hrad
    (hpch ▸ hD₁.prime_residueChar) (hg _ (hpch ▸ hD₁.le_residueChar))
    (logBaseChangeStratum_dim_lt hD₁ _) (logBaseChangeStratum_dim_lt hD₂ _)

end BaseChangeStratum

end LargeCharacteristic.Mixed

end
