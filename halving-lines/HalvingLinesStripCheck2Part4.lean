module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk32 : stripCertificateChunkCheck30 2 stripCertificate2 8192 = true := by
  decide +kernel

theorem stripCertificate2_chunk33 : stripCertificateChunkCheck30 2 stripCertificate2 8448 = true := by
  decide +kernel

theorem stripCertificate2_chunk34 : stripCertificateChunkCheck30 2 stripCertificate2 8704 = true := by
  decide +kernel

theorem stripCertificate2_chunk35 : stripCertificateChunkCheck30 2 stripCertificate2 8960 = true := by
  decide +kernel

theorem stripCertificate2_chunk36 : stripCertificateChunkCheck30 2 stripCertificate2 9216 = true := by
  decide +kernel

theorem stripCertificate2_chunk37 : stripCertificateChunkCheck30 2 stripCertificate2 9472 = true := by
  decide +kernel

theorem stripCertificate2_chunk38 : stripCertificateChunkCheck30 2 stripCertificate2 9728 = true := by
  decide +kernel

theorem stripCertificate2_chunk39 : stripCertificateChunkCheck30 2 stripCertificate2 9984 = true := by
  decide +kernel

end HalvingLines
