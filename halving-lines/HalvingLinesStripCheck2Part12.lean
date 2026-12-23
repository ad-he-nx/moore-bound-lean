module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk96 : stripCertificateChunkCheck30 2 stripCertificate2 24576 = true := by
  decide +kernel

theorem stripCertificate2_chunk97 : stripCertificateChunkCheck30 2 stripCertificate2 24832 = true := by
  decide +kernel

theorem stripCertificate2_chunk98 : stripCertificateChunkCheck30 2 stripCertificate2 25088 = true := by
  decide +kernel

theorem stripCertificate2_chunk99 : stripCertificateChunkCheck30 2 stripCertificate2 25344 = true := by
  decide +kernel

theorem stripCertificate2_chunk100 : stripCertificateChunkCheck30 2 stripCertificate2 25600 = true := by
  decide +kernel

theorem stripCertificate2_chunk101 : stripCertificateChunkCheck30 2 stripCertificate2 25856 = true := by
  decide +kernel

theorem stripCertificate2_chunk102 : stripCertificateChunkCheck30 2 stripCertificate2 26112 = true := by
  decide +kernel

theorem stripCertificate2_chunk103 : stripCertificateChunkCheck30 2 stripCertificate2 26368 = true := by
  decide +kernel

end HalvingLines
