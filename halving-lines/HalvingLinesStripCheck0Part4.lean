module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk32 : stripCertificateChunkCheck30 0 stripCertificate0 8192 = true := by
  decide +kernel

theorem stripCertificate0_chunk33 : stripCertificateChunkCheck30 0 stripCertificate0 8448 = true := by
  decide +kernel

theorem stripCertificate0_chunk34 : stripCertificateChunkCheck30 0 stripCertificate0 8704 = true := by
  decide +kernel

theorem stripCertificate0_chunk35 : stripCertificateChunkCheck30 0 stripCertificate0 8960 = true := by
  decide +kernel

theorem stripCertificate0_chunk36 : stripCertificateChunkCheck30 0 stripCertificate0 9216 = true := by
  decide +kernel

theorem stripCertificate0_chunk37 : stripCertificateChunkCheck30 0 stripCertificate0 9472 = true := by
  decide +kernel

theorem stripCertificate0_chunk38 : stripCertificateChunkCheck30 0 stripCertificate0 9728 = true := by
  decide +kernel

theorem stripCertificate0_chunk39 : stripCertificateChunkCheck30 0 stripCertificate0 9984 = true := by
  decide +kernel

end HalvingLines
