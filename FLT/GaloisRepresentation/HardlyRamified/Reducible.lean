/-
Copyright (c) 2026 Philip Haynes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Haynes
-/
module

public import FLT.GaloisRepresentation.HardlyRamified.Lift
public import FLT.GaloisRepresentation.HardlyRamified.Family
public import FLT.GaloisRepresentation.HardlyRamified.Threeadic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import FLT.Mathlib.Topology.Algebra.Module.ModuleTopology
public import FLT.DedekindDomain.AdicValuation
public import FLT.Mathlib.RingTheory.LocalRing.Defs

/-!
# Hardly ramified mod-ℓ representations are reducible (B5)

`b5_of_inputs` proves B5 (Khare–Wintenberger, Ann. of Math. 169 (2009), Thm 5.2, in the form this
project needs) from four explicit hypotheses:

* `LiftsStatement`, `FamilyStatement` and `ThreeAdicStatement`, which `lifts_gives`, `family_gives`
  and `three_adic_gives` derive from this project's `IsHardlyRamified.lifts`,
  `IsHardlyRamified.mem_isCompatible` and `IsHardlyRamified.three_adic`;
* `ChebotarevStatement`, finite-image Frobenius density, which follows from Chebotarev's density
  theorem and is not yet formalised. `chebotarevStatement` is the one `sorry` this file adds.

`b5_of_inputs` itself depends only on `propext`, `Classical.choice` and `Quot.sound`.

The reduction was written by GPT-6.3-Astra in a supervised run on 17 December 2026 and audited by
Claude Code (evidence: virtualnation-ai/helios-workstream-evidence 41d9c62). It has not yet been
reviewed by a person.
-/

@[expose] public section

namespace FLT.B5Reduction

open GaloisRepresentation IsDedekindDomain NumberField
open scoped TensorProduct MonoidAlgebra

-- The same local coefficient structure as in HardlyRamified/Frey.lean.
noncomputable local instance (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] (ZMod p) :=
  RingHom.toAlgebra PadicInt.toZMod

def B5 : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] (_ : 5 ≤ ℓ) (hodd : Odd ℓ)
    {V : Type} [AddCommGroup V] [Module (ZMod ℓ) V]
    [Module.Finite (ZMod ℓ) V] [Module.Free (ZMod ℓ) V]
    (hdim : Module.rank (ZMod ℓ) V = 2) {ρ : GaloisRep ℚ (ZMod ℓ) V},
    IsHardlyRamified hodd hdim ρ → ¬ GaloisRep.IsIrreducible ρ

local notation "Frob" => Field.AbsoluteGaloisGroup.adicArithFrob
local notation "Γ" => Field.absoluteGaloisGroup ℚ
local notation "Places" => HeightOneSpectrum (𝓞 ℚ)

/- The following three input types follow Kevin Buzzard's statements in
FLT/GaloisRepresentation/HardlyRamified/{Lift,Family,Threeadic}.lean (Apache 2.0).
The adapters below check the interfaces. The final theorem takes the inputs explicitly. -/

/-- B6(a) with both universes specialised to Type 0. -/
def LiftsStatement : Prop :=
  ∀ {k : Type} [Finite k] [Field k]
    [TopologicalSpace k] [DiscreteTopology k]
    {p : ℕ} (hpodd : Odd p) [Fact p.Prime]
    [Algebra ℤ_[p] k]
    [IsLocalHom (algebraMap ℤ_[p] k)]
    (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V] [Module.Free k V]
    (hV : Module.rank k V = 2)
    (ρ : GaloisRep ℚ k V) (_ : ρ.IsIrreducible)
    (_ : IsHardlyRamified hpodd hV ρ),
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R)
      (_ : TopologicalSpace R) (_ : IsTopologicalRing R)
      (_ : Algebra ℤ_[p] R) (_ : IsLocalHom (algebraMap ℤ_[p] R))
      (_ : Module.Finite ℤ_[p] R) (_ : Module.Free ℤ_[p] R)
      (_ : IsModuleTopology ℤ_[p] R)
      (_ : Algebra R k) (_ : IsScalarTower ℤ_[p] R k) (_ : ContinuousSMul R k)
      (W : Type) (_ : AddCommGroup W) (_ : Module R W) (_ : Module.Finite R W)
      (_ : Module.Free R W) (hW : Module.rank R W = 2)
      (σ : GaloisRep ℚ R W) (r : k ⊗[R] W ≃ₗ[k] V),
    IsHardlyRamified hpodd hW σ ∧ (σ.baseChange k).conj r = ρ

theorem lifts_gives : LiftsStatement :=
  @IsHardlyRamified.lifts

/-- B6(b), restricted to domains containing the p-adic integers. -/
def FamilyStatement : Prop :=
  ∀ {p : ℕ} (hpodd : Odd p) [hp : Fact p.Prime]
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [IsDomain R]
    [Module.Finite ℤ_[p] R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsLocalRing R] [IsModuleTopology ℤ_[p] R]
    {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    [Module.Free R V] (hv : Module.rank R V = 2) {ρ : GaloisRep ℚ R V}
    (_ : Function.Injective (algebraMap ℤ_[p] R))
    (_ : IsHardlyRamified hpodd hv ρ),
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : GaloisRepFamily ℚ E 2),
    σ.isCompatible ∧
    -- Each odd member has a hardly ramified integral model.
    (∀ {ℓ : ℕ} (hℓ : Fact ℓ.Prime) (hℓodd : Odd ℓ) (φ : E →+* AlgebraicClosure ℚ_[ℓ]),
      ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
        (_ : IsLocalRing A) (_ : Algebra ℤ_[ℓ] A) (_ : Module.Finite ℤ_[ℓ] A)
        (_ : Module.Free ℤ_[ℓ] A) (_ : IsDomain A) (_ : Algebra A (AlgebraicClosure ℚ_[ℓ]))
        (_ : IsScalarTower ℤ_[ℓ] A (AlgebraicClosure ℚ_[ℓ])) (_ : IsModuleTopology ℤ_[ℓ] A)
        (_ : ContinuousSMul A (AlgebraicClosure ℚ_[ℓ]))
        (W : Type) (_ : AddCommGroup W) (_ : Module A W) (_ : Module.Finite A W)
        (_ : Module.Free A W) (hW : Module.rank A W = 2)
        (τ : GaloisRep ℚ A W)
        (r : AlgebraicClosure ℚ_[ℓ] ⊗[A] W ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          Fin 2 → AlgebraicClosure ℚ_[ℓ]),
        IsHardlyRamified hℓodd hW τ ∧
        (τ.baseChange (AlgebraicClosure ℚ_[ℓ])).conj r = σ hℓ φ) ∧
    -- The original representation gives the member at ψ.
    (∃ (_ : Algebra R (AlgebraicClosure ℚ_[p])) (_ : ContinuousSMul R (AlgebraicClosure ℚ_[p]))
      (ψ : E →+* AlgebraicClosure ℚ_[p])
      (r' : AlgebraicClosure ℚ_[p] ⊗[R] V ≃ₗ[AlgebraicClosure ℚ_[p]]
        Fin 2 → AlgebraicClosure ℚ_[p]),
      (ρ.baseChange (AlgebraicClosure ℚ_[p])).conj r' = σ hp ψ)

set_option linter.overlappingInstances false in
theorem family_gives : FamilyStatement := by
  intro p hpodd hp R _ _ _ _ _ _ _ _ V _ _ _ _ hv ρ _ hρ
  exact IsHardlyRamified.mem_isCompatible hpodd hv hρ

/-- B6(c) with both universes specialised to Type 0. -/
def ThreeAdicStatement : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra ℤ_[3] R] [Module.Finite ℤ_[3] R]
    [Module.Free ℤ_[3] R] [TopologicalSpace R] [IsTopologicalRing R] [IsLocalRing R]
    [IsModuleTopology ℤ_[3] R]
    (V : Type) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Free R V]
    (hV : Module.rank R V = 2) {ρ : GaloisRep ℚ R V}
    (_ : IsHardlyRamified (show Odd 3 by decide) hV ρ),
    ∀ p (hp : Nat.Prime p) (hp5 : 5 ≤ p),
      letI v := hp.toHeightOneSpectrumRingOfIntegersRat -- p as a finite place of ℚ
      (ρ.toLocal v (Frob v)).trace _ _ = 1 + p

theorem three_adic_gives : ThreeAdicStatement :=
  @IsHardlyRamified.three_adic

/- The lift ring need not be a domain. We use the family theorem on a quotient
by a prime above zero. First check the local conditions after taking the quotient. -/
section Quotient

variable {R W : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsLocalRing R] [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]

omit [IsLocalRing R] [IsTopologicalRing R] [Module.Finite R W] [Module.Free R W] in
private def space_map {K : Type} [Field K] {B U : Type} [CommRing B] [TopologicalSpace B]
    [AddCommGroup U] [Module B U] (σ : GaloisRep K R W) (τ : GaloisRep K B U)
    (e : W ≃+ U) (he : ∀ g x, e (σ g x) = τ g (e x)) :
    σ.Space →+[Field.absoluteGaloisGroup K] τ.Space where
  toFun := fun w => e w
  map_zero' := e.map_zero
  map_add' := fun x y => e.map_add x y
  map_smul' := fun g x => he g x

omit [IsLocalRing R] [IsTopologicalRing R] [Module.Finite R W] [Module.Free R W] in
private theorem restrict_apply {L : Type} [Field L] (σ : GaloisRep ℚ R W)
    (f : ℚ →+* L) (g : Field.absoluteGaloisGroup L) :
    σ.map f g = σ (Field.absoluteGaloisGroup.map f g) := rfl

/- The same finite flat group scheme works after an equivariant additive identification. -/
omit [IsLocalRing R] [IsTopologicalRing R] [Module.Finite R W] [Module.Free R W] in
private theorem transfer_flat {B U : Type} [CommRing B] [TopologicalSpace B]
    [AddCommGroup U] [Module B U] (v : Places)
    {σ : GaloisRep ℚ R W} {τ : GaloisRep ℚ B U}
    (e : W ≃+ U) (he : ∀ g x, e (σ g x) = τ g (e x))
    (h : σ.HasFlatProlongationAt v) : τ.HasFlatProlongationAt v := by
  let F := space_map (σ.toLocal v) (τ.toLocal v) e (by
    intro g x
    unfold GaloisRep.toLocal
    rw [restrict_apply, restrict_apply]
    exact he _ x)
  obtain ⟨G, c, hopf, flat, fin, et, f, hf⟩ := h
  refine ⟨G, c, hopf, flat, fin, et, ?_⟩
  refine ⟨F.comp f, ?_⟩
  exact e.bijective.comp hf

open TensorProduct TensorProduct.AlgebraTensorModule in
private theorem quotient_flat (P : Ideal R) [P.IsPrime] (v : Places)
    (σ : GaloisRep ℚ R W) (h : σ.IsFlatAt v) : (σ.baseChange (R ⧸ P)).IsFlatAt v := by
  constructor
  intro J hJ
  -- Pull J back to an open ideal I of R. The two reductions have isomorphic
  -- coefficient rings, and cancellation of the intermediate tensor factor
  -- identifies their Galois actions.
  let f := (Ideal.Quotient.mkₐ R J).comp (Ideal.Quotient.mkₐ R P)
  have hf : Function.Surjective f :=
    (Ideal.Quotient.mkₐ_surjective R J).comp (Ideal.Quotient.mkₐ_surjective R P)
  let I := RingHom.ker f
  have hI : IsOpen (I : Set R) := by
    have e : (I : Set R) = (algebraMap R (R ⧸ P)) ⁻¹' (J : Set (R ⧸ P)) := by
      ext x
      change Ideal.Quotient.mk J (Ideal.Quotient.mk P x) = 0 ↔ Ideal.Quotient.mk P x ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [e]
    exact hJ.preimage (continuous_algebraMap _ _)
  let B := (R ⧸ P) ⧸ J
  let b : (R ⧸ I) ≃ₐ[R] B := Ideal.quotientKerAlgEquivOfSurjective hf
  let e := (TensorProduct.congr b.toLinearEquiv (LinearEquiv.refl R W)).toAddEquiv.trans
    (cancelBaseChange R (R ⧸ P) B B W).symm.toAddEquiv
  refine transfer_flat v e ?_ (h.cond I hI)
  intro g x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w => rfl

open TensorProduct TensorProduct.AlgebraTensorModule in
private theorem quotient_hardly {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] (ho : Odd p)
    (hd : Module.rank R W = 2) (P : Ideal R) [P.IsPrime]
    (hd' : Module.rank (R ⧸ P) ((R ⧸ P) ⊗[R] W) = 2)
    {σ : GaloisRep ℚ R W} (h : IsHardlyRamified ho hd σ) :
    IsHardlyRamified ho hd' (σ.baseChange (R ⧸ P)) := by
  refine ⟨?_, ?_, quotient_flat P _ σ h.isFlat, ?_⟩
  · intro g
    change LinearMap.det ((σ g).baseChange (R ⧸ P)) = _
    rw [LinearMap.det_baseChange]
    change algebraMap R (R ⧸ P) (σ.det g) = _
    rw [h.det g, ← IsScalarTower.algebraMap_apply]
  · intro q hq hne
    haveI := h.isUnramified q hq hne
    infer_instance
  -- Tensor the quotient character at 2 and identify the new rank-one module
  -- (R/P) ⊗ R with the new coefficient ring.
  obtain ⟨π, hπ, δ, ht⟩ := h.isTameAtTwo
  let e := AlgebraTensorModule.rid R (R ⧸ P) (R ⧸ P)
  let π' := e.toLinearMap.comp (π.baseChange (R ⧸ P))
  let δ' := (δ.baseChange (R ⧸ P)).conj e
  have hh := ht 1 0
  have hπ' (a : R ⧸ P) (x : W) : π' (a ⊗ₜ[R] x) = π x • a := by
    exact rid_tmul (R ⧸ P) (π x) a
  refine ⟨π', ?_, δ', fun g x => ⟨?_, ?_, ?_⟩⟩
  · intro y
    obtain ⟨w, hw⟩ := hπ 1
    exact ⟨y ⊗ₜ[R] w, by rw [hπ', hw, one_smul]⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a w =>
      change π' (a ⊗ₜ[R] (σ.map (algebraMap ℚ ℚ_[2]) g w)) = e (δ.baseChange _ g (e.symm _))
      rw [hπ', (ht g w).1]
      change _ = e (δ.baseChange _ g (e.symm (e (a ⊗ₜ[R] π w))))
      rw [LinearEquiv.symm_apply_apply, GaloisRep.baseChange_tmul]
      exact (rid_tmul (R ⧸ P) _ _).symm
  · dsimp only [δ']
    rw [GaloisRep.ker_conj]
    exact hh.2.1.trans δ.ker_baseChange
  · intro s
    dsimp only [δ']
    rw [← map_mul, GaloisRep.conj_apply, map_mul]
    have hj : δ.baseChange (R ⧸ P) s * δ.baseChange (R ⧸ P) s = 1 := by
      exact (map_mul (Module.End.baseChangeHom R (R ⧸ P) R) (δ s) (δ s)).symm.trans
        (by rw [hh.2.2 s, map_one])
    rw [hj]
    exact e.conj_id

end Quotient

/-- The image of the chosen local arithmetic Frobenius in the absolute Galois group. -/
noncomputable def frobAt (v : Places) : Γ :=
  Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) (Frob v)

private theorem prime_avoid {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    (p : 𝓞 ℚ) ∉ hq.toHeightOneSpectrumRingOfIntegersRat.asIdeal := by
  change Rat.ringOfIntegersEquiv p ∉ Ideal.span {(q : ℤ)}
  rw [map_natCast, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)

private theorem local_frob {R W : Type} [CommRing R] [TopologicalSpace R]
    [AddCommGroup W] [Module R W] (σ : GaloisRep ℚ R W) (v : Places) :
    σ.toLocal v (Frob v) = σ (frobAt v) := by
  unfold GaloisRep.toLocal frobAt
  rw [restrict_apply]
  exact congrArg (fun f : ℚ →+* v.adicCompletion ℚ =>
    σ (Field.absoluteGaloisGroup.map f (Frob v))) (Subsingleton.elim _ _)

section Traces

variable {R W : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]

omit [IsTopologicalRing R] in
private theorem trace_change (σ : GaloisRep ℚ R W)
    {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [Algebra R A] [ContinuousSMul R A] {U : Type} [AddCommGroup U] [Module A U]
    (r : A ⊗[R] W ≃ₗ[A] U) (g : Γ) :
    LinearMap.trace A U ((σ.baseChange A).conj r g) =
      algebraMap R A (LinearMap.trace R W (σ g)) := by
  rw [GaloisRep.conj_apply, LinearMap.trace_conj']
  exact LinearMap.trace_baseChange (σ g) A

omit [TopologicalSpace R] [IsTopologicalRing R] in
private theorem trace_poly {E : Type} [Field E] [IsDomain R]
    (f : Module.End R W) (P : Polynomial E) (φ : E →+* R)
    (he : f.charpoly = P.map φ) :
    LinearMap.trace R W f = φ (-P.nextCoeff) := by
  let b := Module.Free.chooseBasis R W
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix, he, Polynomial.nextCoeff_map φ.injective, map_neg]

/- No compatibility of the two maps from the p-adics into the algebraic closure is needed. -/
omit [TopologicalSpace R] [IsTopologicalRing R] in
private theorem domain_embedding {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [IsDomain R] {K : Type} [Field K] [CharZero K]
    (f : R →+* K) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p])
  rw [RingHom.comap_ker]
  by_contra hn
  have hm := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal hn)
  have hp : (p : ℤ_[p]) ∈ RingHom.ker (f.comp (algebraMap ℤ_[p] R)) := by
    rw [hm, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [RingHom.mem_ker, map_natCast] at hp
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp

set_option linter.overlappingInstances false in
private theorem domain_traces (hf : FamilyStatement) (ht : ThreeAdicStatement)
    {p : ℕ} [hp : Fact p.Prime] (ho : Odd p)
    [Algebra ℤ_[p] R] [IsDomain R] [Module.Finite ℤ_[p] R] [IsLocalRing R]
    [IsModuleTopology ℤ_[p] R] (hi : Function.Injective (algebraMap ℤ_[p] R))
    (hd : Module.rank R W = 2) {σ : GaloisRep ℚ R W} (hσ : IsHardlyRamified ho hd σ) :
    ∃ S : Finset Places, ∀ (q : ℕ) (hq : q.Prime), 5 ≤ q → q ≠ p →
      hq.toHeightOneSpectrumRingOfIntegersRat ∉ S →
      LinearMap.trace R W (σ (frobAt hq.toHeightOneSpectrumRingOfIntegersRat)) = 1 + q := by
  obtain ⟨E, _, _, s, hc₀, hm, hσ₀⟩ := hf ho hd hi hσ
  obtain ⟨S, P, hc⟩ := hc₀
  obtain ⟨_, _, ψ, r, hr⟩ := hσ₀
  let φ := (IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosure ℚ_[3]).toRingHom
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, _, _, U, _, _, _, _, hU, τ, u, hτ, hu⟩ :=
    hm (inferInstance : Fact (Nat.Prime 3)) (by decide) φ
  refine ⟨S, ?_⟩
  intro q hq h5 hqp hs
  let v := hq.toHeightOneSpectrumRingOfIntegersRat
  have he₃ := (hc (inferInstance : Fact (Nat.Prime 3)) φ v hs
    (prime_avoid (by decide : Nat.Prime 3) hq (by omega))).2
  have he := (hc hp ψ v hs (prime_avoid hp.out hq hqp)).2
  rw [← hu, local_frob] at he₃
  rw [← hr, local_frob] at he
  have h₃ := trace_poly _ _ _ he₃
  have h := trace_poly _ _ _ he
  have t := ht U hU hτ q hq h5
  rw [local_frob] at t
  -- Compute the common trace in E using the embedding at 3.
  have tp : -(P v).nextCoeff = 1 + q := by
    apply φ.injective
    rw [← h₃, trace_change, t, map_add, map_one, map_natCast, map_add, map_one, map_natCast]
  apply domain_embedding (p := p) (algebraMap R (AlgebraicClosure ℚ_[p]))
  rw [trace_change, tp, map_add, map_one, map_natCast] at h
  rw [h, map_add, map_one, map_natCast]

end Traces

/- Choose a characteristic-zero component of the lift. Every such component
specialises to the original residue map because the lift ring is local. -/
private theorem lift_traces (hf : FamilyStatement) (ht : ThreeAdicStatement)
    {p : ℕ} [hp : Fact p.Prime] (ho : Odd p)
    {R W : Type} [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
    [IsModuleTopology ℤ_[p] R] [Algebra R (ZMod p)]
    [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]
    (hd : Module.rank R W = 2) {σ : GaloisRep ℚ R W} (hσ : IsHardlyRamified ho hd σ) :
    ∃ S : Finset Places, ∀ (q : ℕ) (hq : q.Prime), 5 ≤ q → q ≠ p →
      hq.toHeightOneSpectrumRingOfIntegersRat ∉ S →
      algebraMap R (ZMod p) (LinearMap.trace R W
        (σ (frobAt hq.toHeightOneSpectrumRingOfIntegersRat))) = 1 + q := by
  obtain ⟨P, _, hP, hzero⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal ℤ_[p]) (⊥ : Ideal R) (by simp [← RingHom.ker_eq_comap_bot])
  have hi : Function.Injective (algebraMap ℤ_[p] (R ⧸ P)) := by
    rw [RingHom.injective_iff_ker_eq_bot, IsScalarTower.algebraMap_eq ℤ_[p] R (R ⧸ P),
      ← RingHom.comap_ker]
    change Ideal.comap (algebraMap ℤ_[p] R) (RingHom.ker (Ideal.Quotient.mk P)) = ⊥
    rw [Ideal.mk_ker, hzero]
  haveI : IsModuleTopology ℤ_[p] (R ⧸ P) :=
    (IsModuleTopology.trans ℤ_[p] R (R ⧸ P)).mpr inferInstance
  have hd' : Module.rank (R ⧸ P) ((R ⧸ P) ⊗[R] W) = 2 := by
    rw [← Module.finrank_eq_rank, Module.finrank_baseChange, Module.finrank_eq_rank, hd]
  obtain ⟨S, hS⟩ := domain_traces hf ht ho hi hd' (quotient_hardly ho hd P hd' hσ)
  have hle : P ≤ RingHom.ker (algebraMap R (ZMod p)) := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
      (ZMod.ringHom_surjective (algebraMap R (ZMod p))))]
    exact IsLocalRing.le_maximalIdeal hP.ne_top
  let f := Ideal.Quotient.lift P (algebraMap R (ZMod p)) (fun x hx => hle hx)
  refine ⟨S, ?_⟩
  intro q hq h5 hne hv
  let g := frobAt hq.toHeightOneSpectrumRingOfIntegersRat
  have h : algebraMap R (R ⧸ P) (LinearMap.trace R W (σ g)) = 1 + q :=
    (LinearMap.trace_baseChange (σ g) (R ⧸ P)).symm.trans (hS q hq h5 hne hv)
  exact (congrArg f h).trans (by rw [map_add, map_one, map_natCast])

section Cyclotomic

open IsLocalRing

/-- At this particular place of the rationals the residue field has exactly q elements. -/
private noncomputable def residue_equiv {q : ℕ} (hq : q.Prime) :
    ResidueField (hq.toHeightOneSpectrumRingOfIntegersRat.adicCompletionIntegers ℚ) ≃+*
      ZMod q :=
  (HeightOneSpectrum.ResidueFieldEquivCompletionResidueField ℚ
    hq.toHeightOneSpectrumRingOfIntegersRat).symm.trans
    ((Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv
      (Ideal.map_comap_of_surjective Rat.ringOfIntegersEquiv
        Rat.ringOfIntegersEquiv.surjective (Ideal.span {(q : ℤ)})).symm).trans
      (Int.quotientSpanNatEquivZMod q))

/- Arithmetic Frobenius acts on roots of order prime to q by the q-th power. -/
private theorem local_pow {q : ℕ} (hq : q.Prime) {m : ℕ} (hm : ¬ q ∣ m)
    (ζ : AlgebraicClosure (hq.toHeightOneSpectrumRingOfIntegersRat.adicCompletion ℚ))
    (hz : IsPrimitiveRoot ζ m) :
    Frob hq.toHeightOneSpectrumRingOfIntegersRat ζ = ζ ^ q := by
  let v := hq.toHeightOneSpectrumRingOfIntegersRat
  let O := v.adicCompletionIntegers ℚ
  let L := AlgebraicClosure (v.adicCompletion ℚ)
  let C := IntegralClosure O L
  let Q := maximalIdeal C
  have he : Q.under O = maximalIdeal O :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q)
  have hn : (m : O) ∉ Q.under O := by
    rw [he, ← Ideal.Quotient.eq_zero_iff_mem]
    change residue O (m : O) ≠ 0
    rw [← (residue_equiv hq).injective.ne_iff, map_zero, map_natCast, map_natCast]
    exact mt (ZMod.natCast_eq_zero_iff m q).mp hm
  have hn' : (m : C) ∉ Q := by
    change algebraMap O C (m : O) ∉ Q at hn
    rwa [map_natCast] at hn
  have hc : Nat.card (O ⧸ Q.under O) = q := by
    rw [he]
    exact (Nat.card_congr (residue_equiv hq).toEquiv).trans (Nat.card_zmod q)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))
  have hi : IsIntegral O ζ := IsIntegral.of_pow hm0 (by rw [hz.pow_eq_one]; exact isIntegral_one)
  let z : C := ⟨ζ, hi⟩
  have hz' : z ^ m = 1 := by
    exact Subtype.ext hz.pow_eq_one
  have h := (Field.AbsoluteGaloisGroup.isArithFrobAt_adicArithFrob v).apply_of_pow_eq_one hz' hn'
  rw [hc] at h
  exact congrArg (algebraMap C L) h

/-- The full p-adic identity follows by comparing the action on every p-power root. -/
private theorem cyclo_frob {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hne : q ≠ p) :
    (cyclotomicCharacter (AlgebraicClosure ℚ) p
      (frobAt hq.toHeightOneSpectrumRingOfIntegersRat).toRingEquiv).val = q := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (p ^ n)
  let v := hq.toHeightOneSpectrumRingOfIntegersRat
  let f := algebraMap ℚ (v.adicCompletion ℚ)
  have hm : ¬ q ∣ p ^ n := fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow h))
  have hg : frobAt v ζ = ζ ^ q := by
    apply (AlgebraicClosure.map f).injective
    rw [map_pow]
    exact (Field.absoluteGaloisGroup.lift_map f (Frob v) ζ).trans
      (local_pow hq hm _ (hz.map_of_injective (AlgebraicClosure.map f).injective))
  rw [map_natCast]
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec p _ _ hz.pow_eq_one, ZMod.val_natCast]
  exact hg.trans (by rw [hz.eq_orderOf, pow_mod_orderOf])

end Cyclotomic

section TraceTest

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [Module.Finite k V]

/-- For a traceless two by two matrix its square is scalar. -/
private theorem square_zero_of_traces (hd : Module.finrank k V = 2) (h2 : (2 : k) ≠ 0)
    (f : Module.End k V) (ht : LinearMap.trace k V f = 0)
    (hs : LinearMap.trace k V (f * f) = 0) : f * f = 0 := by
  let b := Module.finBasisOfFinrankEq k V hd
  let A := LinearMap.toMatrix b b f
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two] at ht
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul, Matrix.trace_fin_two] at hs
  change A 0 0 + A 1 1 = 0 at ht
  change (A * A) 0 0 + (A * A) 1 1 = 0 at hs
  simp only [Matrix.mul_apply, Fin.sum_univ_two, show A 1 1 = -A 0 0 from
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)] at hs
  have h : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 0 := by
    apply (mul_eq_zero.mp (show 2 * (A 0 0 * A 0 0 + A 0 1 * A 1 0) = 0 by
      linear_combination hs)).resolve_left h2
  apply (LinearMap.toMatrix b b).injective
  rw [LinearMap.toMatrix_mul, map_zero]
  change A * A = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.zero_apply, show A 1 1 = -A 0 0 from eq_neg_of_add_eq_zero_left
        (add_comm _ _ |>.trans ht)] <;> first | linear_combination h | ring

omit [Module.Finite k V] in
private theorem cyclic (r : Representation k G V) [r.IsIrreducible] {v : V} (hv : v ≠ 0)
    (w : V) : ∃ a : k[G], r.asAlgebraHom a v = w := by
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective k[G]
    (show r.asModuleEquiv.symm v ≠ 0 by simpa using hv) (r.asModuleEquiv.symm w)
  refine ⟨a, ?_⟩
  change a • r.asModuleEquiv.symm v = r.asModuleEquiv.symm w at ha
  simpa only [r.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] using
    congrArg r.asModuleEquiv ha

omit [Module.Finite k V] in
/-- A nonzero vector of a simple module of dimension two cannot transform by a character. -/
private theorem moves (r : Representation k G V) [r.IsIrreducible]
    (hd : Module.finrank k V = 2) {v : V} (hv : v ≠ 0) (χ : k[G] →ₐ[k] k) :
    ∃ x : k[G], χ x = 0 ∧ r.asAlgebraHom x v ≠ 0 := by
  by_contra! h
  suffices Module.finrank k V = 1 by omega
  apply (finrank_eq_one_iff_of_nonzero' v hv).mpr
  intro w
  obtain ⟨a, ha⟩ := cyclic r hv w
  refine ⟨χ a, ?_⟩
  have hz := h (a - algebraMap k k[G] (χ a)) (by rw [map_sub, χ.commutes, Algebra.algebraMap_self_apply, sub_self])
  rw [map_sub, r.asAlgebraHom.commutes, LinearMap.sub_apply, ha, sub_eq_zero] at hz
  exact hz.symm

/-- Special trace test.  Intersecting the kernels of two characters gives an ideal.
On a simple module of dimension two it could move a vector and then send it back.
But all its operators have square zero. -/
private theorem trace_test (r : Representation k G V) (hd : Module.finrank k V = 2)
    (h2 : (2 : k) ≠ 0) (χ : G →* k)
    (ht : ∀ g, LinearMap.trace k V (r g) = 1 + χ g) : ¬ r.IsIrreducible := by
  intro hirr
  let ε := MonoidAlgebra.lift k k G (1 : G →* k)
  let δ := MonoidAlgebra.lift k k G χ
  have htr (a : k[G]) : LinearMap.trace k V (r.asAlgebraHom a) = ε a + δ a := by
    induction a using MonoidAlgebra.induction_on with
    | hM g => simp [ε, δ, ht]
    | hadd x y hx hy => simp only [map_add, hx, hy]; abel
    | hsmul c x hx => simp only [map_smul, hx, smul_add]
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨x, hx, hxv⟩ := moves r hd hv ε
  obtain ⟨y, hy, hyv⟩ := moves r hd hxv δ
  obtain ⟨z, hz⟩ := cyclic r hyv v
  let a := z * (y * x)
  have ha : r.asAlgebraHom a v = v := by simpa [a] using hz
  have he : ε a = 0 := by simp [a, hx]
  have hd' : δ a = 0 := by simp [a, hy]
  have hs := square_zero_of_traces hd h2 (r.asAlgebraHom a)
    (by rw [htr, he, hd', add_zero]) (by rw [← map_mul, htr]; simp [he, hd'])
  exact hv (by simpa only [Module.End.mul_apply, ha, LinearMap.zero_apply] using
    DFunLike.congr_fun hs v)

end TraceTest

/-- Weak finite-image Frobenius input. Allowing powers is sufficient.
There is no assertion about the distribution of chosen representatives. -/
def ChebotarevStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (_ : 5 ≤ p)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (_ : Module.rank (ZMod p) V = 2) (ρ : GaloisRep ℚ (ZMod p) V)
    (S : Finset Places) (g : Γ),
    ∃ (q : ℕ) (hq : q.Prime), 5 ≤ q ∧ q ≠ p ∧
      hq.toHeightOneSpectrumRingOfIntegersRat ∉ S ∧
      ∃ (n : ℕ) (u : (Module.End (ZMod p) V)ˣ),
        ρ g = u.val * ρ (frobAt hq.toHeightOneSpectrumRingOfIntegersRat) ^ n * (u⁻¹).val

private theorem trace_iff_det {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (hd : Module.finrank k V = 2) (a : Module.End k V) :
    LinearMap.trace k V a = 1 + LinearMap.det a ↔ LinearMap.det (a - 1) = 0 := by
  let b := Module.finBasisOfFinrankEq k V hd
  rw [LinearMap.trace_eq_matrix_trace k b, ← LinearMap.det_toMatrix b,
    ← LinearMap.det_toMatrix b (a - 1), map_sub, LinearMap.toMatrix_one,
    Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  constructor <;> intro h <;> linear_combination -h

/-- Having eigenvalue one survives taking arbitrary powers and conjugating. -/
private theorem trace_power_conj {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (hd : Module.finrank k V = 2) (a : Module.End k V)
    (ha : LinearMap.trace k V a = 1 + LinearMap.det a) (n : ℕ) (u : (Module.End k V)ˣ) :
    LinearMap.trace k V (u.val * a ^ n * (u⁻¹).val) =
      1 + LinearMap.det (u.val * a ^ n * (u⁻¹).val) := by
  rw [trace_iff_det hd]
  have he : u.val * a ^ n * (u⁻¹).val - 1 = u.val * (a ^ n - 1) * (u⁻¹).val := by
    rw [mul_sub, mul_one, sub_mul, Units.mul_inv]
  rw [he, ← geom_sum_mul, map_mul, map_mul, map_mul, (trace_iff_det hd a).mp ha]
  simp

private theorem residual_test (hc : ChebotarevStatement)
    {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (ho : Odd p)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] [Module.Free (ZMod p) V]
    (hd : Module.rank (ZMod p) V = 2) {ρ : GaloisRep ℚ (ZMod p) V}
    (hρ : IsHardlyRamified ho hd ρ) (S : Finset Places)
    (hS : ∀ (q : ℕ) (hq : q.Prime), 5 ≤ q → q ≠ p →
      hq.toHeightOneSpectrumRingOfIntegersRat ∉ S →
      LinearMap.trace (ZMod p) V (ρ (frobAt hq.toHeightOneSpectrumRingOfIntegersRat)) = 1 + q) :
    ¬ ρ.IsIrreducible := by
  have hd' : Module.finrank (ZMod p) V = 2 := Module.finrank_eq_of_rank_eq (by simpa using hd)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide)
      (by omega : 2 < p))
  apply trace_test ρ.toRepresentation hd' h2 ρ.det.toMonoidHom
  intro g
  change LinearMap.trace (ZMod p) V (ρ g) = 1 + LinearMap.det (ρ g)
  obtain ⟨q, hq, hq5, hne, hs, n, u, hu⟩ := hc h5 hd ρ S g
  rw [hu]
  apply trace_power_conj hd'
  rw [hS q hq hq5 hne hs]
  change _ = 1 + ρ.det _
  rw [hρ.det, cyclo_frob hq hne, map_natCast]

/-- Conditional reduction of B5 to the three project inputs and finite-image
Frobenius coverage up to powers and conjugacy. -/
theorem b5_of_inputs (h₁ : LiftsStatement) (h₂ : FamilyStatement) (h₃ : ThreeAdicStatement)
    (h₄ : ChebotarevStatement) : B5 := by
  intro p hp h5 ho V _ _ _ _ hd ρ hρ hirr
  obtain ⟨R, _, _, _, _, _, _, _, _, _, _, _, _, W, _, _, _, _, hW, σ, r, hσ, hr⟩ :=
    h₁ ho V hd ρ hirr hρ
  obtain ⟨S, hS⟩ := lift_traces h₂ h₃ ho hW hσ
  refine residual_test h₄ h5 ho hd hρ S ?_ hirr
  intro q hq hq5 hne hs
  rw [← hr, trace_change]
  exact hS q hq hq5 hne hs

/-- Finite-image Frobenius density, a consequence of Chebotarev's density theorem (for example
Sutherland, MIT 18.785 (2018), Lecture 28, Theorem 28.9) applied to the finite Galois extension cut
out by the kernel of `ρ`. Not yet formalised. -/
theorem chebotarevStatement : ChebotarevStatement :=
  sorry

/-- B5: a continuous, hardly ramified two-dimensional mod-ℓ representation of `Γ ℚ`, `ℓ ≥ 5`,
is reducible. -/
theorem b5 : B5 :=
  b5_of_inputs lifts_gives family_gives three_adic_gives chebotarevStatement

end FLT.B5Reduction
